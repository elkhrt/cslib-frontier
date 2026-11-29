module

public import CslibFrontier.Computability.Circuit.NNF.Basic
public import CslibFrontier.Computability.Communication.MultiPartition

import CslibFrontier.Computability.Circuit.NNF.Rectangle
import Mathlib.Data.Finset.Piecewise

/-!
# Disjoint Balanced-Rectangle Partitions for Deterministic Decomposable NNF

Every deterministic decomposable negation normal form (`d-DNNF`) over `n ≥ 2` variables admits a
partition of its accepted set `C.toFun ⁻¹' {true}` into `C.size` **pairwise-disjoint** balanced
combinatorial rectangles (`exists_disjoint_balanced_partition`).

This strengthens the balanced-rectangle cover theorem for general decomposable NNF circuits from
a cover to an exact disjoint partition under determinism, by descending deterministically along
heavy children of conjunctions and the uniquely satisfied child of deterministic disjunctions.
-/

public section

namespace Cslib.Circuits.NNF

open Set Cslib.Circuits Cslib.Communication.MultiPartition

variable {ι N : Type*} [DecidableEq ι] [Fintype ι]

private theorem isBalanced_iff_card {X : Finset ι} :
    IsBalanced X ↔ Fintype.card ι ≤ 3 * X.card ∧ 3 * X.card ≤ 2 * Fintype.card ι := by
  have := X.card_le_univ
  simp only [IsBalanced, Finset.card_compl]
  omega

/-- Deterministic heavy-child descent relation in a `d-DNNF`: `DetPath C x u v` holds when the
unique deterministic descent from `u` on input `x` terminates at `v`. -/
private inductive DetPath (C : NNF ι N) (x : ι → Bool) : N → N → Prop
  | balanced {u : N} : C.eval x u = true → IsBalanced (C.vars u) → DetPath C x u u
  | smallOrLeft {u l r : N} :
      ¬ IsBalanced (C.vars u) → C.gate u = .or l r → C.eval x l = true →
      3 * (C.vars l).card < Fintype.card ι → DetPath C x u u
  | smallOrRight {u l r : N} :
      ¬ IsBalanced (C.vars u) → C.gate u = .or l r → C.eval x l = false → C.eval x r = true →
      3 * (C.vars r).card < Fintype.card ι → DetPath C x u u
  | stepAndLeft {u l r v : N} :
      ¬ IsBalanced (C.vars u) → C.gate u = .and l r → (C.vars r).card ≤ (C.vars l).card →
      C.eval x r = true → DetPath C x l v → DetPath C x u v
  | stepAndRight {u l r v : N} :
      ¬ IsBalanced (C.vars u) → C.gate u = .and l r → (C.vars l).card < (C.vars r).card →
      C.eval x l = true → DetPath C x r v → DetPath C x u v
  | stepOrLeft {u l r v : N} :
      ¬ IsBalanced (C.vars u) → C.gate u = .or l r → C.eval x l = true →
      ¬ (3 * (C.vars l).card < Fintype.card ι) → DetPath C x l v → DetPath C x u v
  | stepOrRight {u l r v : N} :
      ¬ IsBalanced (C.vars u) → C.gate u = .or l r → C.eval x l = false → C.eval x r = true →
      ¬ (3 * (C.vars r).card < Fintype.card ι) → DetPath C x r v → DetPath C x u v

private theorem detPath_eval_start {C : NNF ι N} {x : ι → Bool} {u v : N}
    (hp : DetPath C x u v) : C.eval x u = true := by
  induction hp with
  | balanced h _ => exact h
  | smallOrLeft _ hg hl _ => simp [NNF.eval_or hg, hl]
  | smallOrRight _ hg _ hr _ => simp [NNF.eval_or hg, hr]
  | stepAndLeft _ hg _ hr _ ih => simp [NNF.eval_and hg, ih, hr]
  | stepAndRight _ hg _ hl _ ih => simp [NNF.eval_and hg, hl, ih]
  | stepOrLeft _ hg hl _ _ _ => simp [NNF.eval_or hg, hl]
  | stepOrRight _ hg _ hr _ _ _ => simp [NNF.eval_or hg, hr]

private inductive DetTerm (C : NNF ι N) (x : ι → Bool) (v : N) : Prop
  | balanced : C.eval x v = true → IsBalanced (C.vars v) → DetTerm C x v
  | smallOrLeft {l r : N} :
      ¬ IsBalanced (C.vars v) → C.gate v = .or l r → C.eval x l = true →
      3 * (C.vars l).card < Fintype.card ι → DetTerm C x v
  | smallOrRight {l r : N} :
      ¬ IsBalanced (C.vars v) → C.gate v = .or l r → C.eval x l = false → C.eval x r = true →
      3 * (C.vars r).card < Fintype.card ι → DetTerm C x v

private theorem detPath_target_term {C : NNF ι N} {x : ι → Bool} {u v : N}
    (hp : DetPath C x u v) : DetTerm C x v := by
  induction hp with
  | balanced h hb => exact .balanced h hb
  | smallOrLeft hnb hg hl hs => exact .smallOrLeft hnb hg hl hs
  | smallOrRight hnb hg hl hr hs => exact .smallOrRight hnb hg hl hr hs
  | stepAndLeft _ _ _ _ _ ih => exact ih
  | stepAndRight _ _ _ _ _ ih => exact ih
  | stepOrLeft _ _ _ _ _ ih => exact ih
  | stepOrRight _ _ _ _ _ _ ih => exact ih

private theorem detPath_vars_subset {C : NNF ι N} {x : ι → Bool} {u v : N}
    (hp : DetPath C x u v) : C.vars v ⊆ C.vars u := by
  induction hp with
  | balanced _ _ => exact Subset.rfl
  | smallOrLeft _ _ _ _ => exact Subset.rfl
  | smallOrRight _ _ _ _ _ => exact Subset.rfl
  | stepAndLeft _ hg _ _ _ ih => exact ih.trans (NNF.vars_and hg ▸ Finset.subset_union_left)
  | stepAndRight _ hg _ _ _ ih => exact ih.trans (NNF.vars_and hg ▸ Finset.subset_union_right)
  | stepOrLeft _ hg _ _ _ ih => exact ih.trans (NNF.vars_or hg ▸ Finset.subset_union_left)
  | stepOrRight _ hg _ _ _ _ ih => exact ih.trans (NNF.vars_or hg ▸ Finset.subset_union_right)

private theorem detPath_target_large {C : NNF ι N} {x : ι → Bool} {u v : N}
    (hp : DetPath C x u v) (hlarge : Fintype.card ι ≤ 3 * (C.vars u).card) :
    Fintype.card ι ≤ 3 * (C.vars v).card := by
  induction hp with
  | balanced _ _ => exact hlarge
  | smallOrLeft _ _ _ _ => exact hlarge
  | smallOrRight _ _ _ _ _ => exact hlarge
  | @stepAndLeft u l r _ hnb hg hcmp _ _ ih =>
    have hcard : (C.vars u).card ≤ (C.vars l).card + (C.vars r).card :=
      NNF.vars_and hg ▸ Finset.card_union_le _ _
    have hbig : 2 * Fintype.card ι < 3 * (C.vars u).card := by
      by_contra h; exact hnb (isBalanced_iff_card.mpr ⟨hlarge, by omega⟩)
    exact ih (by omega)
  | @stepAndRight u l r _ hnb hg hcmp _ _ ih =>
    have hcard : (C.vars u).card ≤ (C.vars l).card + (C.vars r).card :=
      NNF.vars_and hg ▸ Finset.card_union_le _ _
    have hbig : 2 * Fintype.card ι < 3 * (C.vars u).card := by
      by_contra h; exact hnb (isBalanced_iff_card.mpr ⟨hlarge, by omega⟩)
    exact ih (by omega)
  | stepOrLeft _ _ _ hns _ ih => exact ih (by omega)
  | stepOrRight _ _ _ _ hns _ ih => exact ih (by omega)

private theorem detPath_unique {C : NNF ι N} {x : ι → Bool} {u v₁ v₂ : N}
    (h1 : DetPath C x u v₁) (h2 : DetPath C x u v₂) : v₁ = v₂ := by
  induction h1 generalizing v₂ with
  | balanced _ hb =>
    cases h2 with
    | balanced => rfl
    | smallOrLeft hnb => exact absurd hb hnb
    | smallOrRight hnb => exact absurd hb hnb
    | stepAndLeft hnb => exact absurd hb hnb
    | stepAndRight hnb => exact absurd hb hnb
    | stepOrLeft hnb => exact absurd hb hnb
    | stepOrRight hnb => exact absurd hb hnb
  | smallOrLeft hnb hg hl hs =>
    cases h2 with
    | balanced _ hb => exact absurd hb hnb
    | smallOrLeft => rfl
    | smallOrRight => rfl
    | stepAndLeft _ hg' => rw [hg] at hg'; cases hg'
    | stepAndRight _ hg' => rw [hg] at hg'; cases hg'
    | stepOrLeft _ hg' _ hns => rw [hg] at hg'; cases hg'; exact absurd hs hns
    | stepOrRight _ hg' hl' => rw [hg] at hg'; cases hg'; simp [hl] at hl'
  | smallOrRight hnb hg hl _ hs =>
    cases h2 with
    | balanced _ hb => exact absurd hb hnb
    | smallOrLeft => rfl
    | smallOrRight => rfl
    | stepAndLeft _ hg' => rw [hg] at hg'; cases hg'
    | stepAndRight _ hg' => rw [hg] at hg'; cases hg'
    | stepOrLeft _ hg' hl' => rw [hg] at hg'; cases hg'; simp [hl] at hl'
    | stepOrRight _ hg' _ _ hns => rw [hg] at hg'; cases hg'; exact absurd hs hns
  | stepAndLeft hnb hg hcmp _ _ ih =>
    cases h2 with
    | balanced _ hb => exact absurd hb hnb
    | smallOrLeft _ hg' => rw [hg] at hg'; cases hg'
    | smallOrRight _ hg' => rw [hg] at hg'; cases hg'
    | stepAndLeft _ hg' _ _ hp' => rw [hg] at hg'; cases hg'; exact ih hp'
    | stepAndRight _ hg' hlt => rw [hg] at hg'; cases hg'; omega
    | stepOrLeft _ hg' => rw [hg] at hg'; cases hg'
    | stepOrRight _ hg' => rw [hg] at hg'; cases hg'
  | stepAndRight hnb hg hcmp _ _ ih =>
    cases h2 with
    | balanced _ hb => exact absurd hb hnb
    | smallOrLeft _ hg' => rw [hg] at hg'; cases hg'
    | smallOrRight _ hg' => rw [hg] at hg'; cases hg'
    | stepAndLeft _ hg' hle => rw [hg] at hg'; cases hg'; omega
    | stepAndRight _ hg' _ _ hp' => rw [hg] at hg'; cases hg'; exact ih hp'
    | stepOrLeft _ hg' => rw [hg] at hg'; cases hg'
    | stepOrRight _ hg' => rw [hg] at hg'; cases hg'
  | stepOrLeft hnb hg hl hns _ ih =>
    cases h2 with
    | balanced _ hb => exact absurd hb hnb
    | smallOrLeft _ hg' _ hs => rw [hg] at hg'; cases hg'; exact absurd hs hns
    | smallOrRight _ hg' hl' => rw [hg] at hg'; cases hg'; simp [hl] at hl'
    | stepAndLeft _ hg' => rw [hg] at hg'; cases hg'
    | stepAndRight _ hg' => rw [hg] at hg'; cases hg'
    | stepOrLeft _ hg' _ _ hp' => rw [hg] at hg'; cases hg'; exact ih hp'
    | stepOrRight _ hg' hl' => rw [hg] at hg'; cases hg'; simp [hl] at hl'
  | stepOrRight hnb hg hl _ hns _ ih =>
    cases h2 with
    | balanced _ hb => exact absurd hb hnb
    | smallOrLeft _ hg' hl' => rw [hg] at hg'; cases hg'; simp [hl] at hl'
    | smallOrRight _ hg' _ _ hs => rw [hg] at hg'; cases hg'; exact absurd hs hns
    | stepAndLeft _ hg' => rw [hg] at hg'; cases hg'
    | stepAndRight _ hg' => rw [hg] at hg'; cases hg'
    | stepOrLeft _ hg' hl' => rw [hg] at hg'; cases hg'; simp [hl] at hl'
    | stepOrRight _ hg' _ _ _ hp' => rw [hg] at hg'; cases hg'; exact ih hp'

private theorem exists_detPath (C : NNF ι N) (hn : 2 ≤ Fintype.card ι) (x : ι → Bool) (u : N)
    (heval : C.eval x u = true) (hlarge : Fintype.card ι ≤ 3 * (C.vars u).card) :
    ∃ v, DetPath C x u v := by
  induction u using NNF.induction_on with
  | h u ih =>
    by_cases hb : IsBalanced (C.vars u)
    · exact ⟨u, .balanced heval hb⟩
    have hbig : 2 * Fintype.card ι < 3 * (C.vars u).card := by
      by_contra h; exact hb (isBalanced_iff_card.mpr ⟨hlarge, by omega⟩)
    cases hg : C.gate u with
    | lit _ _ | const _ =>
      have := C.card_vars_le_one_of_not_gate (v := u) (by simp [hg])
      omega
    | and l r =>
      have hlt := C.and_lt u l r hg
      have hev := NNF.eval_and hg ▸ heval
      rw [Bool.and_eq_true] at hev
      have hcard : (C.vars u).card ≤ (C.vars l).card + (C.vars r).card :=
        NNF.vars_and hg ▸ Finset.card_union_le _ _
      by_cases hcmp : (C.vars r).card ≤ (C.vars l).card
      · obtain ⟨v, hv⟩ := ih l hlt.1 hev.1 (by omega)
        exact ⟨v, .stepAndLeft hb hg hcmp hev.2 hv⟩
      · have hlt_r : (C.vars l).card < (C.vars r).card := Nat.lt_of_not_le hcmp
        obtain ⟨v, hv⟩ := ih r hlt.2 hev.2 (by omega)
        exact ⟨v, .stepAndRight hb hg hlt_r hev.1 hv⟩
    | or l r =>
      have hlt := C.or_lt u l r hg
      have hev := NNF.eval_or hg ▸ heval
      rw [Bool.or_eq_true] at hev
      cases hl : C.eval x l with
      | true =>
        by_cases hs : 3 * (C.vars l).card < Fintype.card ι
        · exact ⟨u, .smallOrLeft hb hg hl hs⟩
        · obtain ⟨v, hv⟩ := ih l hlt.1 hl (by omega)
          exact ⟨v, .stepOrLeft hb hg hl hs hv⟩
      | false =>
        have hr : C.eval x r = true := by simpa [hl] using hev
        by_cases hs : 3 * (C.vars r).card < Fintype.card ι
        · exact ⟨u, .smallOrRight hb hg hl hr hs⟩
        · obtain ⟨v, hv⟩ := ih r hlt.2 hr (by omega)
          exact ⟨v, .stepOrRight hb hg hl hr hs hv⟩

private theorem detPath_piecewise {C : NNF ι N} (hdec : C.IsDecomposable) (hdet : C.IsDeterministic)
    {y z : ι → Bool} {u v : N} (hy : DetPath C y u v)
    (hout : ∀ i ∉ C.vars v, z i = y i) (htail : DetPath C z v v) :
    DetPath C z u v := by
  induction hy with
  | balanced _ _ => exact htail
  | smallOrLeft _ _ _ _ => exact htail
  | smallOrRight _ _ _ _ _ => exact htail
  | @stepAndLeft u l r v hnb hg hcmp hyr hsub ih =>
    have hvars_sub := detPath_vars_subset hsub
    have hdisj : Disjoint (C.vars l) (C.vars r) := hdec u l r hg
    have hzr : C.eval z r = C.eval y r := C.eval_congr r fun i hir =>
      hout i fun hiv => Finset.disjoint_left.mp hdisj (hvars_sub hiv) hir
    exact .stepAndLeft hnb hg hcmp (hzr.trans hyr) (ih hout htail)
  | @stepAndRight u l r v hnb hg hcmp hyl hsub ih =>
    have hvars_sub := detPath_vars_subset hsub
    have hdisj : Disjoint (C.vars l) (C.vars r) := hdec u l r hg
    have hzl : C.eval z l = C.eval y l := C.eval_congr l fun i hil =>
      hout i fun hiv => Finset.disjoint_left.mp hdisj hil (hvars_sub hiv)
    exact .stepAndRight hnb hg hcmp (hzl.trans hyl) (ih hout htail)
  | @stepOrLeft u l r v hnb hg _ hns _ ih =>
    have hz_sub := ih hout htail
    exact .stepOrLeft hnb hg (detPath_eval_start hz_sub) hns hz_sub
  | @stepOrRight u l r v hnb hg _ _ hns _ ih =>
    have hz_sub := ih hout htail
    have hzr : C.eval z r = true := detPath_eval_start hz_sub
    have hzl : C.eval z l = false := by
      cases hl : C.eval z l with
      | false => rfl
      | true => exact absurd ⟨hl, hzr⟩ (hdet u l r hg z)
    exact .stepOrRight hnb hg hzl hzr hns hz_sub

/-- Every deterministic decomposable NNF (`d-DNNF`) over `n ≥ 2` variables partitions its accepted
inputs into `C.size` **pairwise-disjoint** balanced rectangles. -/
theorem exists_disjoint_balanced_partition [Fintype N] {C : NNF ι N}
    (hdec : C.IsDecomposable) (hdet : C.IsDeterministic) (hn : 2 ≤ Fintype.card ι) :
    ∃ R : Fin C.size → Set (ι → Bool),
      (∀ i, IsBalancedRectangle (R i)) ∧
      (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
      (⋃ i, R i = C.toFun ⁻¹' {true}) := by
  classical
  set n := Fintype.card ι
  let eN : N ≃ Fin C.size := Fintype.equivFin N
  by_cases hroot : 3 * (C.vars C.root).card < n
  · obtain ⟨X, hX, -, hXb⟩ := exists_isBalanced hn (Finset.subset_univ (C.vars C.root))
      (by omega) (by simp; omega)
    refine ⟨fun i => if eN.symm i = C.root then C.toFun ⁻¹' {true} else ∅,
      fun i => ?_, fun i j hij => ?_, ?_⟩
    · dsimp only
      split_ifs
      · refine isBalancedRectangle_of_piecewise_mem hXb fun x hx _ _ => ?_
        simp only [mem_preimage, mem_singleton_iff, NNF.toFun] at hx ⊢
        rwa [C.eval_congr C.root fun k hk => Finset.piecewise_eq_of_mem _ _ _ (hX hk)]
      · exact isBalancedRectangle_empty hXb
    · dsimp only
      split_ifs with hi hj
      · exact absurd (eN.symm.injective (hi.trans hj.symm)) hij
      · exact disjoint_bot_right
      · exact disjoint_bot_left
      · exact disjoint_bot_left
    · refine subset_antisymm (iUnion_subset fun i => by split_ifs <;> simp) ?_
      intro x hx
      exact mem_iUnion.mpr ⟨eN C.root, by simpa [eN.symm_apply_apply] using hx⟩
  · have hroot_ge : n ≤ 3 * (C.vars C.root).card := Nat.le_of_not_lt hroot
    let fiber : N → Set (ι → Bool) := fun v => {x | DetPath C x C.root v}
    obtain ⟨X₀, -, -, hX₀⟩ := exists_isBalanced hn (Finset.empty_subset Finset.univ)
      (by simp) (by simp; omega)
    have hbal_fiber : ∀ v : N, IsBalancedRectangle (fiber v) := by
      intro v
      by_cases hne : (fiber v).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hv_large : n ≤ 3 * (C.vars v).card := detPath_target_large hx₀ hroot_ge
        by_cases hbv : IsBalanced (C.vars v)
        · refine isBalancedRectangle_of_piecewise_mem hbv fun x hx y hy => ?_
          have hxv : C.eval x v = true := by
            cases detPath_target_term hx with
            | balanced h _ => exact h
            | smallOrLeft hnb => exact absurd hbv hnb
            | smallOrRight hnb => exact absurd hbv hnb
          have hzv : C.eval ((C.vars v).piecewise x y) v = true := by
            rw [C.eval_congr v fun i hi => Finset.piecewise_eq_of_mem _ _ _ hi]; exact hxv
          exact detPath_piecewise hdec hdet hy
            (fun i hi => Finset.piecewise_eq_of_notMem _ _ _ hi) (.balanced hzv hbv)
        · have hv_big : 2 * n < 3 * (C.vars v).card := by
            by_contra h; exact hbv (isBalanced_iff_card.mpr ⟨hv_large, by omega⟩)
          cases detPath_target_term hx₀ with
          | balanced _ hb => exact absurd hb hbv
          | @smallOrLeft l r _ hg _ hsl =>
            have hcard : (C.vars v).card ≤ (C.vars l).card + (C.vars r).card :=
              NNF.vars_or hg ▸ Finset.card_union_le _ _
            have hnsr : ¬ (3 * (C.vars r).card < n) := by omega
            obtain ⟨X, hlX, hXv, hXb⟩ := exists_isBalanced hn
              (NNF.vars_or hg ▸ Finset.subset_union_left) (by omega) (by omega)
            refine isBalancedRectangle_of_piecewise_mem hXb fun x hx y hy => ?_
            have hxl : C.eval x l = true := by
              cases detPath_target_term hx with
              | balanced _ hb => exact absurd hb hbv
              | smallOrLeft _ hg' hl' _ => rw [hg] at hg'; cases hg'; exact hl'
              | smallOrRight _ hg' _ _ hsr => rw [hg] at hg'; cases hg'; exact absurd hsr hnsr
            have hzl : C.eval (X.piecewise x y) l = true := by
              rw [C.eval_congr l fun i hi => Finset.piecewise_eq_of_mem _ _ _ (hlX hi)]; exact hxl
            exact detPath_piecewise hdec hdet hy
              (fun i hi => Finset.piecewise_eq_of_notMem _ _ _ fun hiX => hi (hXv hiX))
              (.smallOrLeft hbv hg hzl hsl)
          | @smallOrRight l r _ hg _ _ hsr =>
            have hcard : (C.vars v).card ≤ (C.vars l).card + (C.vars r).card :=
              NNF.vars_or hg ▸ Finset.card_union_le _ _
            have hnsl : ¬ (3 * (C.vars l).card < n) := by omega
            obtain ⟨X, hrX, hXv, hXb⟩ := exists_isBalanced hn
              (NNF.vars_or hg ▸ Finset.subset_union_right) (by omega) (by omega)
            refine isBalancedRectangle_of_piecewise_mem hXb fun x hx y hy => ?_
            have hxr : C.eval x r = true := by
              cases detPath_target_term hx with
              | balanced _ hb => exact absurd hb hbv
              | smallOrLeft _ hg' _ hsl => rw [hg] at hg'; cases hg'; exact absurd hsl hnsl
              | smallOrRight _ hg' _ hr' _ => rw [hg] at hg'; cases hg'; exact hr'
            have hzr : C.eval (X.piecewise x y) r = true := by
              rw [C.eval_congr r fun i hi => Finset.piecewise_eq_of_mem _ _ _ (hrX hi)]; exact hxr
            have hzl : C.eval (X.piecewise x y) l = false := by
              cases hl : C.eval (X.piecewise x y) l with
              | false => rfl
              | true => exact absurd ⟨hl, hzr⟩ (hdet v l r hg (X.piecewise x y))
            exact detPath_piecewise hdec hdet hy
              (fun i hi => Finset.piecewise_eq_of_notMem _ _ _ fun hiX => hi (hXv hiX))
              (.smallOrRight hbv hg hzl hzr hsr)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        exact isBalancedRectangle_empty hX₀
    refine ⟨fun i => fiber (eN.symm i), fun i => hbal_fiber _, fun i j hij => ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hij (eN.symm.injective (detPath_unique hx1 hx2))
    · refine subset_antisymm (iUnion_subset fun i x hx => detPath_eval_start hx) ?_
      intro x hx
      obtain ⟨v, hv⟩ := exists_detPath C hn x C.root hx hroot_ge
      exact mem_iUnion.mpr ⟨eN v, by simpa [fiber, eN.symm_apply_apply] using hv⟩

end Cslib.Circuits.NNF
