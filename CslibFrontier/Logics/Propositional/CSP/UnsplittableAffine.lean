/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

public import CslibFrontier.Logics.Propositional.CSP.Affine

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FinCases

/-!
# Unsplittable Linear Equations over 𝔽₂ and Minimal Unsatisfiable Subsystems

This module develops `BoolLinEq`, a reduced `Finset`-supported representation of Boolean affine
equations `∑_{w ∈ supp} x(w) = rhs` over `𝔽₂`, bridges `Cslib.Logic.PL.AffineEquation` to
`BoolLinEq`, defines unsplittable equations (`IsUnsplittable`), proves decomposition of valid
equations into unsplittable ones, characterizes binary projections of unsplittable equations of
size `= 2` and `≥ 3`, and establishes connectivity of variable supports for inclusion-minimal
unsatisfiable finite systems of Boolean linear equations.
-/

public section

namespace CslibFrontier.Logics.Propositional.CSP

universe u v

/-- A reduced linear equation `∑_{w ∈ supp} x(w) = rhs` over `𝔽₂`. -/
@[ext]
structure BoolLinEq (W : Type u) where
  /-- Support set of variables with coefficient `1`. -/
  supp : Finset W
  /-- Right-hand side bit. -/
  rhs : Bool
deriving DecidableEq

namespace BoolLinEq

variable {W : Type u}

/-- Satisfaction of a `BoolLinEq` by `x : W → Bool`. -/
@[expose] def Holds (e : BoolLinEq W) (x : W → Bool) : Prop :=
  Cslib.parityOn e.supp x = e.rhs

instance decidableHolds (e : BoolLinEq W) (x : W → Bool) : Decidable (e.Holds x) :=
  inferInstanceAs (Decidable (Cslib.parityOn e.supp x = e.rhs))

/-- Sum (XOR) of two linear equations over `𝔽₂`. -/
@[expose] def add [DecidableEq W] (e₁ e₂ : BoolLinEq W) : BoolLinEq W where
  supp := symmDiff e₁.supp e₂.supp
  rhs := e₁.rhs ^^ e₂.rhs

theorem holds_add [DecidableEq W] {e₁ e₂ : BoolLinEq W} {x : W → Bool}
    (h₁ : e₁.Holds x) (h₂ : e₂.Holds x) : (e₁.add e₂).Holds x := by
  dsimp [Holds, add] at h₁ h₂ ⊢
  rw [Cslib.parityOn_symmDiff, h₁, h₂]

/-- Cancel repeated variables in a `List W` using symmetric difference. -/
@[expose] def symmDiffList [DecidableEq W] : List W → Finset W
  | [] => ∅
  | w :: ws => symmDiff {w} (symmDiffList ws)

theorem parityOn_symmDiffList [DecidableEq W] (l : List W) (x : W → Bool) :
    Cslib.parityOn (symmDiffList l) x = (l.map x).sum := by
  induction l with
  | nil => simp [symmDiffList, Bool.zero_eq_false]
  | cons w ws ih =>
    simp only [symmDiffList, List.map_cons, List.sum_cons, Bool.add_eq_xor]
    rw [Cslib.parityOn_symmDiff, Cslib.parityOn_singleton, ih]

/-- Convert a `Cslib.Logic.PL.AffineEquation W` to a reduced `BoolLinEq W`. -/
@[expose] def ofAffineEquation [DecidableEq W] (e : Cslib.Logic.PL.AffineEquation W) :
    BoolLinEq W where
  supp := symmDiffList e.vars
  rhs := e.rhs

theorem holds_ofAffineEquation [DecidableEq W] (e : Cslib.Logic.PL.AffineEquation W)
    (x : W → Bool) : (ofAffineEquation e).Holds x ↔ e.Holds x := by
  dsimp [Holds, ofAffineEquation, Cslib.Logic.PL.AffineEquation.Holds]
  rw [parityOn_symmDiffList]

/-- Lift a `BoolLinEq U` along an injection `ι : U ↪ W`. -/
@[expose] def map {U : Type v} (ι : U ↪ W) (e : BoolLinEq U) : BoolLinEq W where
  supp := e.supp.map ι
  rhs := e.rhs

theorem holds_map {U : Type v} (ι : U ↪ W) (e : BoolLinEq U) (x : W → Bool) :
    (e.map ι).Holds x ↔ e.Holds (x ∘ ι) := by
  simp only [Holds, map, Cslib.parityOn_eq_sum, Finset.sum_map, Function.comp_apply]

end BoolLinEq

/-- A `BoolLinEq` `e` is **unsplittable** for `R : Set (W → Bool)` if `e.supp` is nonempty,
`e` holds on `R`, and no nonempty proper subset of `e.supp` supports an equation holding on `R`. -/
@[expose] def IsUnsplittable {W : Type u} (R : Set (W → Bool)) (e : BoolLinEq W) : Prop :=
  e.supp.Nonempty ∧ (∀ x ∈ R, e.Holds x) ∧
    ∀ e' : BoolLinEq W, e'.supp.Nonempty → (∀ x ∈ R, e'.Holds x) →
      e'.supp ⊆ e.supp → e'.supp = e.supp

private theorem holds_of_forall_unsplittable_aux {W : Type u}
    {R : Set (W → Bool)} (hR : R.Nonempty) :
    ∀ n : ℕ, ∀ e : BoolLinEq W, e.supp.card ≤ n → (∀ y ∈ R, e.Holds y) →
      ∀ x : W → Bool, (∀ u : BoolLinEq W, IsUnsplittable R u → u.supp ⊆ e.supp → u.Holds x) →
      e.Holds x := by
  classical
  intro n
  induction n with
  | zero =>
    intro e hcard hvalid x _
    have hempty : e.supp = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rcases hR with ⟨y, hy⟩
    have hy_e := hvalid y hy
    dsimp [BoolLinEq.Holds] at hy_e ⊢
    rw [hempty, Cslib.parityOn_empty] at hy_e ⊢
    exact hy_e
  | succ k ih =>
    intro e hcard hvalid x hx
    by_cases hlt : e.supp.card ≤ k
    · exact ih e hlt hvalid x hx
    · have hne : e.supp.Nonempty := Finset.card_pos.mp (by omega)
      by_cases huns : IsUnsplittable R e
      · exact hx e huns Finset.Subset.rfl
      · simp only [IsUnsplittable, not_and, not_forall, exists_prop] at huns
        obtain ⟨e', he'ne, he'val, he'sub, he'ne_eq⟩ := huns hne hvalid
        have he'ssub : e'.supp ⊂ e.supp := Finset.ssubset_iff_subset_ne.mpr ⟨he'sub, he'ne_eq⟩
        have he'card : e'.supp.card ≤ k := by
          have := Finset.card_lt_card he'ssub
          omega
        let ediff : BoolLinEq W := e.add e'
        have hediff_supp : ediff.supp = e.supp \ e'.supp := by
          dsimp [ediff, BoolLinEq.add]
          rw [symmDiff_eq_sup_sdiff_inf]
          change (e.supp ∪ e'.supp) \ (e.supp ∩ e'.supp) = e.supp \ e'.supp
          rw [Finset.union_eq_left.mpr he'sub, Finset.inter_eq_right.mpr he'sub]
        have hediff_sub : ediff.supp ⊆ e.supp := by
          rw [hediff_supp]; exact Finset.sdiff_subset
        have hediff_card : ediff.supp.card ≤ k := by
          rw [hediff_supp, Finset.card_sdiff_of_subset he'sub]
          have hpos : 0 < e'.supp.card := Finset.card_pos.mpr he'ne
          omega
        have hediff_val : ∀ y ∈ R, ediff.Holds y := fun y hy =>
          BoolLinEq.holds_add (hvalid y hy) (he'val y hy)
        have hxe' := ih e' he'card he'val x fun u hu husub => hx u hu (husub.trans he'sub)
        have hxediff := ih ediff hediff_card hediff_val x fun u hu husub =>
          hx u hu (husub.trans hediff_sub)
        have he_eq : e'.add ediff = e := by
          ext w
          · dsimp [BoolLinEq.add, ediff]
            rw [symmDiff_comm, symmDiff_symmDiff_cancel_right]
          · dsimp [BoolLinEq.add, ediff]
            cases e.rhs <;> cases e'.rhs <;> rfl
        rw [← he_eq]
        exact BoolLinEq.holds_add hxe' hxediff

/-- **Unsplittable Decomposition Lemma**: for nonempty `R`, any valid linear equation is implied
by the unsplittable equations supported in a subset of its variables. -/
theorem holds_of_forall_unsplittable {W : Type u}
    {R : Set (W → Bool)} (hR : R.Nonempty) (e : BoolLinEq W) (hvalid : ∀ y ∈ R, e.Holds y)
    {x : W → Bool} (hx : ∀ u : BoolLinEq W, IsUnsplittable R u → u.supp ⊆ e.supp → u.Holds x) :
    e.Holds x :=
  holds_of_forall_unsplittable_aux hR e.supp.card e le_rfl hvalid x hx

/-- Every nonempty finite parity-preserved relation is defined by a finite `Finset` of
unsplittable equations. -/
theorem exists_unsplittable_finset_of_parity {W : Type u} [Finite W]
    {R : Set (W → Bool)} (hR : R.Nonempty)
    (hpoly : Cslib.Logic.IsPolymorphism (Cslib.parity 3) R) :
    ∃ U : Finset (BoolLinEq W), (∀ u ∈ U, IsUnsplittable R u) ∧
      ∀ x : W → Bool, x ∈ R ↔ ∀ u ∈ U, u.Holds x := by
  classical
  let _ := Fintype.ofFinite W
  obtain ⟨F, hF⟩ := (Cslib.Logic.PL.isPolymorphism_parity_iff_exists_affineSystem R).mp hpoly
  let allEqs : Finset (BoolLinEq W) :=
    ((Finset.univ : Finset W).powerset ×ˢ (Finset.univ : Finset Bool)).image
      fun p => ⟨p.1, p.2⟩
  let U : Finset (BoolLinEq W) := allEqs.filter fun u => IsUnsplittable R u
  refine ⟨U, fun u hu => (Finset.mem_filter.mp hu).2, fun x => ⟨?_, ?_⟩⟩
  · intro hx u hu
    exact (Finset.mem_filter.mp hu).2.2.1 x hx
  · intro hx
    rw [hF]
    intro e heF
    rw [← BoolLinEq.holds_ofAffineEquation e x]
    apply holds_of_forall_unsplittable hR (BoolLinEq.ofAffineEquation e)
    · intro y hy
      rw [BoolLinEq.holds_ofAffineEquation]
      exact (hF y).mp hy e heF
    · intro u hu _
      apply hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨(u.supp, u.rhs), Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.mem_univ _⟩, ?_⟩, hu⟩
      cases u; rfl

/-- For a nonempty parity-preserved relation `R` and `w₁ ≠ w₂`, either the projection of `R` onto
`(w₁, w₂)` is all of `Bool × Bool`, or some nonempty valid equation has support inside
`{w₁, w₂}`. -/
theorem binary_proj_dichotomy {W : Type u} [DecidableEq W]
    {R : Set (W → Bool)} (hR : R.Nonempty)
    (hpoly : Cslib.Logic.IsPolymorphism (Cslib.parity 3) R)
    {w₁ w₂ : W} (hne : w₁ ≠ w₂) :
    (∀ b₁ b₂ : Bool, ∃ x ∈ R, x w₁ = b₁ ∧ x w₂ = b₂) ∨
      (∃ e : BoolLinEq W, e.supp.Nonempty ∧ e.supp ⊆ {w₁, w₂} ∧ ∀ y ∈ R, e.Holds y) := by
  classical
  let proj₂ : (W → Bool) → (Fin 2 → Bool) := fun x => ![x w₁, x w₂]
  let R₂ : Set (Fin 2 → Bool) := proj₂ '' R
  have hpoly₂ : Cslib.Logic.IsPolymorphism (Cslib.parity 3) R₂ := by
    rw [Cslib.Logic.PL.isPolymorphism_parity_iff]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    have hxyz := (Cslib.Logic.PL.isPolymorphism_parity_iff.mp hpoly) x hx y hy z hz
    refine ⟨x + y + z, hxyz, ?_⟩
    ext i; fin_cases i <;> rfl
  by_cases hfull : ∀ b₁ b₂ : Bool, ![b₁, b₂] ∈ R₂
  · left
    intro b₁ b₂
    rcases hfull b₁ b₂ with ⟨x, hx, hx₂⟩
    refine ⟨x, hx, ?_, ?_⟩
    · simpa [proj₂] using congrFun hx₂ 0
    · simpa [proj₂] using congrFun hx₂ 1
  · right
    push Not at hfull
    rcases hfull with ⟨b₁, b₂, hnot⟩
    obtain ⟨ae, hae_val, hae_not⟩ :=
      Cslib.Logic.PL.exists_separating_affineEquation hpoly₂ hnot
    let e₂ := BoolLinEq.ofAffineEquation ae
    have he₂_val : ∀ u ∈ R₂, e₂.Holds u := fun u hu =>
      (BoolLinEq.holds_ofAffineEquation ae u).mpr (hae_val u hu)
    have he₂_not : ¬ e₂.Holds ![b₁, b₂] := by
      rwa [BoolLinEq.holds_ofAffineEquation]
    have he₂_ne : e₂.supp.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rcases hR with ⟨x₀, hx₀⟩
      have h0 := he₂_val (proj₂ x₀) ⟨x₀, hx₀, rfl⟩
      dsimp [BoolLinEq.Holds] at h0 he₂_not
      rw [hempty, Cslib.parityOn_empty] at h0 he₂_not
      exact he₂_not h0
    let ι : Fin 2 ↪ W := ⟨![w₁, w₂], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩
    refine ⟨e₂.map ι, ?_, ?_, ?_⟩
    · simpa [BoolLinEq.map] using he₂_ne
    · intro w hw
      rw [BoolLinEq.map, Finset.mem_map] at hw
      rcases hw with ⟨i, _, rfl⟩
      dsimp [ι]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro y hy
      rw [BoolLinEq.holds_map]
      have hcomp : y ∘ ι = proj₂ y := by ext i; fin_cases i <;> rfl
      rw [hcomp]
      exact he₂_val (proj₂ y) ⟨y, hy, rfl⟩

/-- If `e` is unsplittable with `3 ≤ e.supp.card`, then every pair of distinct variables in
`e.supp` projects onto all of `Bool × Bool`. -/
theorem surj_pair_of_unsplittable_card_ge_three {W : Type u}
    {R : Set (W → Bool)} (hR : R.Nonempty)
    (hpoly : Cslib.Logic.IsPolymorphism (Cslib.parity 3) R)
    {e : BoolLinEq W} (he : IsUnsplittable R e) (hcard : 3 ≤ e.supp.card)
    {w₁ w₂ : W} (hw₁ : w₁ ∈ e.supp) (hw₂ : w₂ ∈ e.supp) (hne : w₁ ≠ w₂) :
    ∀ b₁ b₂ : Bool, ∃ x ∈ R, x w₁ = b₁ ∧ x w₂ = b₂ := by
  classical
  rcases binary_proj_dichotomy hR hpoly hne with hfull | ⟨e', he'ne, he'sub, he'val⟩
  · exact hfull
  · exfalso
    have he'e : e'.supp ⊆ e.supp := he'sub.trans (fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption)
    have heq := he.2.2 e' he'ne he'val he'e
    have hle : e'.supp.card ≤ 2 := (Finset.card_le_card he'sub).trans Finset.card_le_two
    rw [heq] at hle
    omega

/-- Any variable in an unsplittable equation of size `≥ 2` takes both `false` and `true` values
on `R`. -/
theorem both_bools_of_unsplittable_card_ge_two {W : Type u}
    {R : Set (W → Bool)} (_hR : R.Nonempty)
    {e : BoolLinEq W} (he : IsUnsplittable R e) (hcard : 2 ≤ e.supp.card)
    {w : W} (hw : w ∈ e.supp) (b : Bool) :
    ∃ x ∈ R, x w = b := by
  classical
  by_contra hnone
  push Not at hnone
  let e' : BoolLinEq W := ⟨{w}, !b⟩
  have he'sub : e'.supp ⊆ e.supp := Finset.singleton_subset_iff.mpr hw
  have he'val : ∀ x ∈ R, e'.Holds x := fun x hx => by
    dsimp [BoolLinEq.Holds, e']
    rw [Cslib.parityOn_singleton]
    have hneq := hnone x hx
    cases hx' : x w <;> cases b <;> simp_all
  have heq := he.2.2 e' (Finset.singleton_nonempty w) he'val he'sub
  have h1 : e'.supp.card = 1 := Finset.card_singleton w
  rw [heq] at h1
  omega

/-- For a binary unsplittable equation `e` (`e.supp = {w₁, w₂}`), `R` projects onto
`{(b₁, b₁ ^^ e.rhs) | b₁ : Bool}`. -/
theorem binary_of_unsplittable_card_eq_two {W : Type u}
    {R : Set (W → Bool)} (hR : R.Nonempty) [DecidableEq W]
    {e : BoolLinEq W} (he : IsUnsplittable R e)
    {w₁ w₂ : W} (hne : w₁ ≠ w₂) (hsupp : e.supp = {w₁, w₂}) :
    ∀ b₁ : Bool, ∃ x ∈ R, x w₁ = b₁ ∧ x w₂ = (b₁ ^^ e.rhs) := by
  intro b₁
  have hcard : 2 ≤ e.supp.card := by rw [hsupp, Finset.card_pair hne]
  have hw₁ : w₁ ∈ e.supp := by rw [hsupp]; simp
  obtain ⟨x, hxR, hxw₁⟩ := both_bools_of_unsplittable_card_ge_two hR he hcard hw₁ b₁
  refine ⟨x, hxR, hxw₁, ?_⟩
  have hxholds := he.2.1 x hxR
  dsimp [BoolLinEq.Holds] at hxholds
  rw [hsupp, Cslib.parityOn_insert (by simp [hne]), Cslib.parityOn_singleton, hxw₁] at hxholds
  cases hb₁ : b₁ <;> cases hx₂ : x w₂ <;> simp_all

/-- An inclusion-minimal unsatisfiable subset `ℰ₀ ⊆ ℰ` induces a nonempty variable set `S` such
that every nontrivial partition of `S` splits at least one equation in `ℰ₀`. -/
theorem exists_minimal_unsat_subset {W : Type u} [DecidableEq W]
    (ℰ : Finset (BoolLinEq W)) (hne_supp : ∀ e ∈ ℰ, e.supp.Nonempty)
    (hunsat : ¬ ∃ x : W → Bool, ∀ e ∈ ℰ, e.Holds x) :
    ∃ ℰ₀ ⊆ ℰ, ℰ₀.Nonempty ∧
      (∀ e ∈ ℰ₀, e.supp.Nonempty) ∧
      (¬ ∃ x : W → Bool, ∀ e ∈ ℰ₀, e.Holds x) ∧
      (∀ e ∈ ℰ₀, ∃ x : W → Bool, ∀ e' ∈ ℰ₀.erase e, e'.Holds x) ∧
      let S := ℰ₀.biUnion (fun e => e.supp)
      S.Nonempty ∧
      ∀ S₁ ⊆ S, S₁.Nonempty → (S \ S₁).Nonempty →
        ∃ e ∈ ℰ₀, (e.supp ∩ S₁).Nonempty ∧ (e.supp ∩ (S \ S₁)).Nonempty := by
  have haux : ∀ k : ℕ, ∀ F ⊆ ℰ, F.card ≤ k →
      (¬ ∃ x : W → Bool, ∀ e ∈ F, e.Holds x) →
      ∃ F₀ ⊆ F, (¬ ∃ x : W → Bool, ∀ e ∈ F₀, e.Holds x) ∧
        ∀ e ∈ F₀, ∃ x : W → Bool, ∀ e' ∈ F₀.erase e, e'.Holds x := by
    intro k
    induction k with
    | zero =>
      intro F hFsub hcard hFu
      exfalso
      have hFe : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      apply hFu
      exact ⟨fun _ => false, fun e he => by simp [hFe] at he⟩
    | succ k ih =>
      intro F hFsub hcard hFu
      by_cases hlt : F.card ≤ k
      · exact ih F hFsub hlt hFu
      · by_cases hmin : ∀ e ∈ F, ∃ x : W → Bool, ∀ e' ∈ F.erase e, e'.Holds x
        · exact ⟨F, Finset.Subset.rfl, hFu, hmin⟩
        · rw [not_forall] at hmin
          rcases hmin with ⟨e, he⟩
          rw [not_imp] at he
          rcases he with ⟨heF, hFne⟩
          have hcard' : (F.erase e).card ≤ k := by
            have := Finset.card_erase_lt_of_mem heF
            omega
          obtain ⟨F₀, hF₀sub, hF₀u, hF₀min⟩ :=
            ih (F.erase e) ((Finset.erase_subset e F).trans hFsub) hcard' hFne
          exact ⟨F₀, hF₀sub.trans (Finset.erase_subset e F), hF₀u, hF₀min⟩
  obtain ⟨ℰ₀, hℰ₀sub, hℰ₀u, hℰ₀min⟩ := haux ℰ.card ℰ Finset.Subset.rfl le_rfl hunsat
  have hℰ₀ne : ℰ₀.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro heq
    apply hℰ₀u
    exact ⟨fun _ => false, fun e he => by simp [heq] at he⟩
  have hsupp_ne : ∀ e ∈ ℰ₀, e.supp.Nonempty := fun e he => hne_supp e (hℰ₀sub he)
  let S := ℰ₀.biUnion (fun e => e.supp)
  have hSne : S.Nonempty := by
    rcases hℰ₀ne with ⟨e, he⟩
    rcases hsupp_ne e he with ⟨w, hw⟩
    exact ⟨w, Finset.mem_biUnion.mpr ⟨e, he, hw⟩⟩
  refine ⟨ℰ₀, hℰ₀sub, hℰ₀ne, hsupp_ne, hℰ₀u, hℰ₀min, hSne, ?_⟩
  intro S₁ hS₁sub hS₁ne hS₂ne
  by_contra hsplit
  push Not at hsplit
  have hclass : ∀ e ∈ ℰ₀, e.supp ⊆ S₁ ∨ Disjoint e.supp S₁ := by
    intro e he
    by_cases hmeet : (e.supp ∩ S₁).Nonempty
    · left
      intro w hw
      by_contra hw1
      have hw2 : w ∈ S \ S₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, hw⟩, hw1⟩
      have hne2 : (e.supp ∩ (S \ S₁)).Nonempty := ⟨w, Finset.mem_inter.mpr ⟨hw, hw2⟩⟩
      exact hne2.ne_empty (hsplit e he hmeet)
    · right
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hmeet)
  rcases hS₁ne with ⟨w₁, hw₁⟩
  rcases Finset.mem_biUnion.mp (hS₁sub hw₁) with ⟨e₁, he₁, hw₁e⟩
  rcases hS₂ne with ⟨w₂, hw₂⟩
  rcases Finset.mem_sdiff.mp hw₂ with ⟨hw₂S, hw₂n⟩
  rcases Finset.mem_biUnion.mp hw₂S with ⟨e₂, he₂, hw₂e⟩
  have he₂_not : ¬ e₂.supp ⊆ S₁ := fun h => hw₂n (h hw₂e)
  obtain ⟨x₁, hx₁⟩ := hℰ₀min e₂ he₂
  obtain ⟨x₂, hx₂⟩ := hℰ₀min e₁ he₁
  let x : W → Bool := fun w => if w ∈ S₁ then x₁ w else x₂ w
  apply hℰ₀u
  refine ⟨x, fun e he => ?_⟩
  rcases hclass e he with hsub | hdisj
  · have hcongr : Cslib.parityOn e.supp x = Cslib.parityOn e.supp x₁ :=
      Cslib.parityOn_congr fun w hw => by simp only [x, hsub hw, ↓reduceIte]
    dsimp [BoolLinEq.Holds]
    rw [hcongr]
    have hne : e ≠ e₂ := fun heq => he₂_not (heq ▸ hsub)
    exact hx₁ e (Finset.mem_erase.mpr ⟨hne, he⟩)
  · have hcongr : Cslib.parityOn e.supp x = Cslib.parityOn e.supp x₂ :=
      Cslib.parityOn_congr fun w hw => by
        simp only [x, Finset.disjoint_left.mp hdisj hw, ↓reduceIte]
    dsimp [BoolLinEq.Holds]
    rw [hcongr]
    have hne : e ≠ e₁ := fun heq => by
      have hw₁e' : w₁ ∈ e.supp := heq ▸ hw₁e
      exact absurd hw₁ (Finset.disjoint_left.mp hdisj hw₁e')
    exact hx₂ e (Finset.mem_erase.mpr ⟨hne, he⟩)

end CslibFrontier.Logics.Propositional.CSP
