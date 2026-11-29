module

public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Projection
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Affine-Projection Elimination for the Permanent and Program Homogenization

Helper infrastructure for algebraic complexity reductions to the permanent:

* `isProjection_permanent_of_isAffineProjection`: two-vertex bypass gadget eliminating affine
  entries from a permanent matrix over any commutative semiring.
* `mulGateProd`, `exists_program_hom_decomp`: linear decomposition of every wire's homogeneous
  components in terms of degree-1 inputs and strict-split multiplication pairs.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Cslib.Circuits Cslib.Circuits.Arithmetic Finset MvPolynomial

/-! ### Part 1: Affine projections of the permanent are ordinary projections -/

section AffineToProjection

variable {R : Type*} [CommSemiring R]

/-- Two-vertex bypass matrix replacing the single entry `(i₀, j₀)` of `M` (assumed equal to
`a * x + b`) with `b`, routed through two auxiliary vertices whose entries are `a, x, 1, 0`. -/
private def bypassMatrix {α : Type*} [DecidableEq α] (M : Matrix α α R)
    (i₀ j₀ : α) (a x b : R) : Matrix (α ⊕ Fin 2) (α ⊕ Fin 2) R
  | .inl i, .inl j => if i = i₀ ∧ j = j₀ then b else M i j
  | .inl i, .inr 0 => if i = i₀ then a else 0
  | .inl _, .inr 1 => 0
  | .inr 0, .inl _ => 0
  | .inr 0, .inr 0 => 1
  | .inr 0, .inr 1 => x
  | .inr 1, .inl j => if j = j₀ then 1 else 0
  | .inr 1, .inr 0 => 0
  | .inr 1, .inr 1 => 1

/-- The 3-cycle on `α ⊕ Fin 2` sending `.inl i₀ ↦ .inr 1 ↦ .inr 0 ↦ .inl i₀`. -/
private def bypassCycle {α : Type*} [DecidableEq α] (i₀ : α) : Equiv.Perm (α ⊕ Fin 2) :=
  Equiv.swap (.inl i₀) (.inr (1 : Fin 2)) * Equiv.swap (.inr (1 : Fin 2)) (.inr (0 : Fin 2))

private theorem bypassCycle_inr0 {α : Type*} [DecidableEq α] (i₀ : α) :
    bypassCycle i₀ (.inr 0) = .inl i₀ := by
  simp [bypassCycle, Equiv.Perm.mul_apply]

private theorem bypassCycle_inr1 {α : Type*} [DecidableEq α] (i₀ : α) :
    bypassCycle i₀ (.inr 1) = .inr 0 := by
  have h1 : (Sum.inr (0 : Fin 2) : α ⊕ Fin 2) ≠ .inl i₀ := Sum.inr_ne_inl
  have h2 : (Sum.inr (0 : Fin 2) : α ⊕ Fin 2) ≠ .inr (1 : Fin 2) := by simp
  simp [bypassCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h1, h2]

private theorem bypassCycle_inl_self {α : Type*} [DecidableEq α] (i₀ : α) :
    bypassCycle i₀ (.inl i₀) = .inr 1 := by
  have h1 : (Sum.inl i₀ : α ⊕ Fin 2) ≠ .inr (1 : Fin 2) := Sum.inl_ne_inr
  have h2 : (Sum.inl i₀ : α ⊕ Fin 2) ≠ .inr (0 : Fin 2) := Sum.inl_ne_inr
  simp [bypassCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h1, h2]

private theorem bypassCycle_inl_ne {α : Type*} [DecidableEq α] {i₀ i : α} (hi : i ≠ i₀) :
    bypassCycle i₀ (.inl i) = .inl i := by
  have h1 : (Sum.inl i : α ⊕ Fin 2) ≠ .inr (1 : Fin 2) := Sum.inl_ne_inr
  have h2 : (Sum.inl i : α ⊕ Fin 2) ≠ .inr (0 : Fin 2) := Sum.inl_ne_inr
  have h3 : (Sum.inl i : α ⊕ Fin 2) ≠ .inl i₀ := fun h ↦ hi (Sum.inl.inj h)
  simp [bypassCycle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h1, h2, h3]

/-- The 2-vertex bypass gadget preserves the permanent whenever `M i₀ j₀ = a * x + b`. -/
private theorem permanent_bypassMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α R) (i₀ j₀ : α) (a x b : R) (hM : M i₀ j₀ = a * x + b) :
    (bypassMatrix M i₀ j₀ a x b).permanent = M.permanent := by
  classical
  let M' := bypassMatrix M i₀ j₀ a x b
  let emb1 : Equiv.Perm α → Equiv.Perm (α ⊕ Fin 2) :=
    fun τ ↦ Equiv.sumCongr τ (Equiv.refl (Fin 2))
  let emb2 : Equiv.Perm α → Equiv.Perm (α ⊕ Fin 2) :=
    fun τ ↦ bypassCycle i₀ * Equiv.sumCongr τ (Equiv.refl (Fin 2))
  have hemb1_inj : Function.Injective emb1 := by
    intro τ₁ τ₂ h
    ext j
    have h' := congrArg (fun σ : Equiv.Perm (α ⊕ Fin 2) ↦ σ (.inl j)) h
    simpa [emb1] using h'
  have hemb2_inj : Function.Injective emb2 := by
    intro τ₁ τ₂ h
    have h' : Equiv.sumCongr τ₁ (Equiv.refl (Fin 2)) = Equiv.sumCongr τ₂ (Equiv.refl (Fin 2)) :=
      mul_left_cancel h
    exact hemb1_inj h'
  let S₁ : Finset (Equiv.Perm (α ⊕ Fin 2)) := Finset.univ.image emb1
  let F : Finset (Equiv.Perm α) := Finset.univ.filter fun τ ↦ τ j₀ = i₀
  let S₂ : Finset (Equiv.Perm (α ⊕ Fin 2)) := F.image emb2
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    obtain ⟨τ₁, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨τ₂, -, hEq⟩ := Finset.mem_image.mp h2
    have h0 := congrArg (fun ρ : Equiv.Perm (α ⊕ Fin 2) ↦ ρ (.inr 0)) hEq
    simp [emb1, emb2, Equiv.Perm.mul_apply, bypassCycle_inr0] at h0
  have hzero : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (α ⊕ Fin 2))),
      σ ∉ S₁ ∪ S₂ → ∏ v, M' (σ v) v = 0 := by
    intro σ _ hnot
    by_contra hne
    have hne_at : ∀ v : α ⊕ Fin 2, M' (σ v) v ≠ 0 :=
      fun v hv ↦ hne (Finset.prod_eq_zero (Finset.mem_univ v) hv)
    have hcol0 := hne_at (.inr 0)
    have hfin2 : ∀ r : Fin 2, r = 0 ∨ r = 1 := fun r ↦ by fin_cases r <;> simp
    cases hσ0 : σ (.inr 0) with
    | inr k =>
      rcases hfin2 k with rfl | rfl
      · -- `σ (.inr 0) = .inr 0`
        have hcol1 := hne_at (.inr 1)
        cases hσ1 : σ (.inr 1) with
        | inl i => simp [M', bypassMatrix, hσ1] at hcol1
        | inr k₁ =>
          rcases hfin2 k₁ with rfl | rfl
          · have : (Sum.inr (1 : Fin 2) : α ⊕ Fin 2) = .inr 0 := σ.injective (hσ1.trans hσ0.symm)
            simp at this
          · -- `σ (.inr 1) = .inr 1`, so `σ` restricts to `Perm α`
            have hinl : ∀ j : α, ∃ i : α, σ (.inl j) = .inl i := by
              intro j
              cases hj : σ (.inl j) with
              | inl i => exact ⟨i, rfl⟩
              | inr r =>
                rcases hfin2 r with rfl | rfl
                · exact absurd (σ.injective (hj.trans hσ0.symm)) (by simp)
                · exact absurd (σ.injective (hj.trans hσ1.symm)) (by simp)
            have hsymm : ∀ i : α, ∃ j : α, σ.symm (.inl i) = .inl j := by
              intro i
              cases hi : σ.symm (.inl i) with
              | inl j => exact ⟨j, rfl⟩
              | inr r =>
                rcases hfin2 r with rfl | rfl
                · have := congrArg σ hi
                  rw [Equiv.apply_symm_apply, hσ0] at this
                  simp at this
                · have := congrArg σ hi
                  rw [Equiv.apply_symm_apply, hσ1] at this
                  simp at this
            choose f hf using hinl
            choose g hg using hsymm
            let τ : Equiv.Perm α :=
              { toFun := f
                invFun := g
                left_inv := fun j ↦ by
                  have := congrArg σ.symm (hf j)
                  rw [Equiv.symm_apply_apply, hg] at this
                  exact Sum.inl.inj this.symm
                right_inv := fun i ↦ by
                  have := congrArg σ (hg i)
                  rw [Equiv.apply_symm_apply, hf] at this
                  exact Sum.inl.inj this.symm }
            have hσeq : emb1 τ = σ := by
              ext v
              cases v with
              | inl j => exact (hf j).symm
              | inr r =>
                rcases hfin2 r with rfl | rfl
                · exact hσ0.symm
                · exact hσ1.symm
            exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, hσeq⟩))
      · simp [M', bypassMatrix, hσ0] at hcol0
    | inl i =>
      have hi : i = i₀ := by
        by_contra hne_i
        simp [M', bypassMatrix, hσ0, hne_i] at hcol0
      subst i
      -- `σ (.inr 0) = .inl i₀`
      have hcol1 := hne_at (.inr 1)
      have hσ1 : σ (.inr 1) = .inr 0 := by
        cases h1 : σ (.inr 1) with
        | inl i => simp [M', bypassMatrix, h1] at hcol1
        | inr k₁ =>
          rcases hfin2 k₁ with rfl | rfl
          · rfl
          · cases hpre : σ.symm (.inr 0) with
            | inl j =>
              have hval := hne_at (.inl j)
              have hσj : σ (.inl j) = .inr 0 := by
                rw [← hpre, Equiv.apply_symm_apply]
              simp [M', bypassMatrix, hσj] at hval
            | inr r =>
              rcases hfin2 r with rfl | rfl
              · have := congrArg σ hpre
                rw [Equiv.apply_symm_apply, hσ0] at this
                simp at this
              · have := congrArg σ hpre
                rw [Equiv.apply_symm_apply, h1] at this
                simp at this
      have hσj0 : σ (.inl j₀) = .inr 1 := by
        cases hpre : σ.symm (.inr 1) with
        | inl j =>
          have hσj : σ (.inl j) = .inr 1 := by rw [← hpre, Equiv.apply_symm_apply]
          have hval := hne_at (.inl j)
          have hj : j = j₀ := by
            by_contra hnej
            simp [M', bypassMatrix, hσj, hnej] at hval
          subst j
          exact hσj
        | inr r =>
          rcases hfin2 r with rfl | rfl
          · have := congrArg σ hpre
            rw [Equiv.apply_symm_apply, hσ0] at this
            simp at this
          · have := congrArg σ hpre
            rw [Equiv.apply_symm_apply, hσ1] at this
            simp at this
      let ρ := (bypassCycle i₀)⁻¹ * σ
      have hρ0 : ρ (.inr 0) = .inr 0 := by
        simp only [ρ, Equiv.Perm.mul_apply, hσ0, Equiv.Perm.inv_def]
        exact (bypassCycle i₀).symm_apply_eq.mpr (bypassCycle_inr0 i₀).symm
      have hρ1 : ρ (.inr 1) = .inr 1 := by
        simp only [ρ, Equiv.Perm.mul_apply, hσ1, Equiv.Perm.inv_def]
        exact (bypassCycle i₀).symm_apply_eq.mpr (bypassCycle_inr1 i₀).symm
      have hinl : ∀ j : α, ∃ i' : α, ρ (.inl j) = .inl i' := by
        intro j
        cases hj : ρ (.inl j) with
        | inl i' => exact ⟨i', rfl⟩
        | inr r =>
          rcases hfin2 r with rfl | rfl
          · exact absurd (ρ.injective (hj.trans hρ0.symm)) (by simp)
          · exact absurd (ρ.injective (hj.trans hρ1.symm)) (by simp)
      have hsymm : ∀ i' : α, ∃ j : α, ρ.symm (.inl i') = .inl j := by
        intro i'
        cases hi' : ρ.symm (.inl i') with
        | inl j => exact ⟨j, rfl⟩
        | inr r =>
          rcases hfin2 r with rfl | rfl
          · have := congrArg ρ hi'
            rw [Equiv.apply_symm_apply, hρ0] at this
            simp at this
          · have := congrArg ρ hi'
            rw [Equiv.apply_symm_apply, hρ1] at this
            simp at this
      choose f hf using hinl
      choose g hg using hsymm
      let τ : Equiv.Perm α :=
        { toFun := f
          invFun := g
          left_inv := fun j ↦ by
            have := congrArg ρ.symm (hf j)
            rw [Equiv.symm_apply_apply, hg] at this
            exact Sum.inl.inj this.symm
          right_inv := fun i' ↦ by
            have := congrArg ρ (hg i')
            rw [Equiv.apply_symm_apply, hf] at this
            exact Sum.inl.inj this.symm }
      have hτj0 : τ j₀ = i₀ := by
        have h1 : ρ (.inl j₀) = .inl i₀ := by
          simp only [ρ, Equiv.Perm.mul_apply, hσj0, Equiv.Perm.inv_def]
          exact (bypassCycle i₀).symm_apply_eq.mpr (bypassCycle_inl_self i₀).symm
        exact Sum.inl.inj ((hf j₀).symm.trans h1)
      have hσeq : emb2 τ = σ := by
        have hρeq : Equiv.sumCongr τ (Equiv.refl (Fin 2)) = ρ := by
          ext v
          cases v with
          | inl j => exact (hf j).symm
          | inr r =>
            rcases hfin2 r with rfl | rfl
            · exact hρ0.symm
            · exact hρ1.symm
        simp [emb2, hρeq, ρ]
      exact hnot (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτj0⟩, hσeq⟩))
  -- Evaluate the sum over `S₁ ∪ S₂`.
  rw [Matrix.permanent, ← Finset.sum_subset (Finset.subset_univ (S₁ ∪ S₂)) hzero,
    Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hemb1_inj h),
    Finset.sum_image (fun _ _ _ _ h ↦ hemb2_inj h)]
  have hsum1 : ∑ τ : Equiv.Perm α, ∏ v : α ⊕ Fin 2, M' (emb1 τ v) v =
      ∑ τ : Equiv.Perm α,
        if τ j₀ = i₀ then b * ∏ j ∈ Finset.univ.erase j₀, M (τ j) j
        else ∏ j : α, M (τ j) j := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Fintype.prod_sum_type, Fin.prod_univ_two]
    have hfin : M' (emb1 τ (.inr 0)) (.inr 0) * M' (emb1 τ (.inr 1)) (.inr 1) = 1 := by
      simp [M', bypassMatrix, emb1]
    rw [hfin, mul_one]
    by_cases hτ : τ j₀ = i₀
    · rw [ite_eq_left hτ, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      congr 1
      · simp [M', bypassMatrix, emb1, hτ]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
        simp [M', bypassMatrix, emb1, hne]
    · rw [ite_eq_right hτ]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hne : ¬ (τ j = i₀ ∧ j = j₀) := by
        rintro ⟨h1, rfl⟩
        exact hτ h1
      simp [M', bypassMatrix, emb1, hne]
  have hsum2 : ∑ τ ∈ F, ∏ v : α ⊕ Fin 2, M' (emb2 τ v) v =
      ∑ τ : Equiv.Perm α,
        if τ j₀ = i₀ then (a * x) * ∏ j ∈ Finset.univ.erase j₀, M (τ j) j else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hτ' : τ j₀ = i₀ := (Finset.mem_filter.mp hτ).2
    rw [Fintype.prod_sum_type, Fin.prod_univ_two,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have h0 : M' (emb2 τ (.inr 0)) (.inr 0) = a := by
      simp [M', bypassMatrix, emb2, Equiv.Perm.mul_apply, bypassCycle_inr0]
    have h1 : M' (emb2 τ (.inr 1)) (.inr 1) = x := by
      simp [M', bypassMatrix, emb2, Equiv.Perm.mul_apply, bypassCycle_inr1]
    have hj0 : M' (emb2 τ (.inl j₀)) (.inl j₀) = 1 := by
      simp [M', bypassMatrix, emb2, Equiv.Perm.mul_apply, hτ', bypassCycle_inl_self]
    have hrest : ∏ j ∈ Finset.univ.erase j₀, M' (emb2 τ (.inl j)) (.inl j) =
        ∏ j ∈ Finset.univ.erase j₀, M (τ j) j := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hnej : j ≠ j₀ := Finset.ne_of_mem_erase hj
      have hnei : τ j ≠ i₀ := fun h ↦ hnej (τ.injective (h.trans hτ'.symm))
      simp [M', bypassMatrix, emb2, Equiv.Perm.mul_apply, bypassCycle_inl_ne hnei, hnej]
    rw [h0, h1, hj0, hrest, one_mul, mul_comm]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib, Matrix.permanent]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  by_cases hτ : τ j₀ = i₀
  · rw [ite_eq_left hτ, ite_eq_left hτ, ← add_mul, add_comm b (a * x), ← hM, ← hτ]
    exact Finset.mul_prod_erase Finset.univ (fun j ↦ M (τ j) j) (Finset.mem_univ j₀)
  · rw [ite_eq_right hτ, ite_eq_right hτ, add_zero]

/-- Eliminating `n` affine entries of a matrix increases the permanent projection dimension by at
most `2 * n`. -/
private theorem isProjection_permanent_of_affine_entries {K : Type*} [CommSemiring K]
    {σ : Type*} :
    ∀ (n : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
      (M : Matrix α α (MvPolynomial σ K)) (s : Finset (α × α)),
      s.card = n →
      (∀ p : α × α, p ∉ s → IsSubstEntry (M p.1 p.2)) →
      (∀ p ∈ s, IsAffine (M p.1 p.2)) →
      IsProjection M.permanent (genericMatrix K (Fintype.card α + 2 * n)).permanent := by
  intro n
  induction n with
  | zero =>
    intro α _ _ M s hcard hsub _
    have hs : s = ∅ := Finset.card_eq_zero.mp hcard
    have hM : IsSubstMatrix M := fun i j ↦ hsub (i, j) (by simp [hs])
    simpa using hM.isProjection_permanent
  | succ n ih =>
    intro α _ _ M s hcard hsub haff
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨i₀, j₀⟩, hmem⟩ := hne
    let s' := s.erase (i₀, j₀)
    have hcard' : s'.card = n := by
      have h1 : (s.erase (i₀, j₀)).card = s.card - 1 := Finset.card_erase_of_mem hmem
      change (s.erase (i₀, j₀)).card = n
      omega
    rcases haff (i₀, j₀) hmem with ⟨b, hb⟩ | ⟨p, a, b, hab⟩
    · -- Already a constant `C b`!
      have hsub' : ∀ q : α × α, q ∉ s' → IsSubstEntry (M q.1 q.2) := by
        intro q hq
        by_cases hqeq : q = (i₀, j₀)
        · subst hqeq
          rw [hb]
          exact .C b
        · exact hsub q (fun hqs ↦ hq (Finset.mem_erase.mpr ⟨hqeq, hqs⟩))
      have haff' : ∀ q ∈ s', IsAffine (M q.1 q.2) :=
        fun q hq ↦ haff q (Finset.mem_of_mem_erase hq)
      exact isProjection_permanent_mono (by omega) (ih M s' hcard' hsub' haff')
    · -- Replace `(i₀, j₀)` with a 2-vertex bypass gadget!
      let M' := bypassMatrix M i₀ j₀ (C a) (X p) (C b)
      have hperm : M'.permanent = M.permanent :=
        permanent_bypassMatrix M i₀ j₀ (C a) (X p) (C b) hab
      let s'' : Finset ((α ⊕ Fin 2) × (α ⊕ Fin 2)) := s'.image (Prod.map Sum.inl Sum.inl)
      have hinj :
          Function.Injective (Prod.map (Sum.inl : α → α ⊕ Fin 2) (Sum.inl : α → α ⊕ Fin 2)) :=
        fun x y h ↦ Prod.ext (Sum.inl.inj (congrArg Prod.fst h))
          (Sum.inl.inj (congrArg Prod.snd h))
      have hcard'' : s''.card = n := by
        rw [Finset.card_image_of_injective _ hinj, hcard']
      have hsub'' : ∀ q : (α ⊕ Fin 2) × (α ⊕ Fin 2), q ∉ s'' → IsSubstEntry (M' q.1 q.2) := by
        rintro ⟨u, v⟩ hnot
        cases u with
        | inl i =>
          cases v with
          | inl j =>
            simp only [M', bypassMatrix]
            by_cases hij : i = i₀ ∧ j = j₀
            · rw [ite_eq_left hij]
              exact .C b
            · rw [ite_eq_right hij]
              have hne' : (i, j) ≠ (i₀, j₀) := fun h ↦
                hij ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
              have hns : (i, j) ∉ s := fun hs ↦
                hnot (Finset.mem_image.mpr ⟨(i, j), Finset.mem_erase.mpr ⟨hne', hs⟩, rfl⟩)
              exact hsub (i, j) hns
          | inr k =>
            fin_cases k
            · simp only [M', bypassMatrix]
              split_ifs
              · exact .C a
              · exact .zero
            · exact .zero
        | inr k =>
          fin_cases k
          · cases v with
            | inl j => exact .zero
            | inr r =>
              fin_cases r
              · exact .one
              · exact .X p
          · cases v with
            | inl j =>
              simp only [M', bypassMatrix]
              split_ifs
              · exact .one
              · exact .zero
            | inr r =>
              fin_cases r
              · exact .zero
              · exact .one
      have haff'' : ∀ q ∈ s'', IsAffine (M' q.1 q.2) := by
        intro q hq
        obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hq
        have hne' : (i, j) ≠ (i₀, j₀) := (Finset.mem_erase.mp hij).1
        have hnot : ¬ (i = i₀ ∧ j = j₀) := fun ⟨h1, h2⟩ ↦ hne' (Prod.ext h1 h2)
        have hMij : M' (.inl i) (.inl j) = M i j := by
          simp [M', bypassMatrix, hnot]
        rw [Prod.map_apply, hMij]
        exact haff (i, j) (Finset.mem_of_mem_erase hij)
      have hres := ih M' s'' hcard'' hsub'' haff''
      rw [hperm, Fintype.card_sum, Fintype.card_fin] at hres
      exact isProjection_permanent_mono (by omega) hres

/-- **Affine-Projection Elimination for the Permanent:** Any affine projection of the `S × S`
generic permanent over a commutative semiring `K` is an ordinary projection of the
`(S + 2 * S^2) × (S + 2 * S^2)` generic permanent. -/
theorem isProjection_permanent_of_isAffineProjection {K : Type*} [CommSemiring K]
    {σ : Type*} {P : MvPolynomial σ K} {S : ℕ}
    (h : IsAffineProjection P (genericMatrix K S).permanent) :
    IsProjection P (genericMatrix K (S + 2 * (S * S))).permanent := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  let M : Matrix (Fin S) (Fin S) (MvPolynomial σ K) :=
    Matrix.of fun i j ↦ ρ (finProdFinEquiv (i, j))
  have hperm : aeval ρ (genericMatrix K S).permanent = M.permanent := by
    rw [AlgHom.map_permanent]
    refine congrArg Matrix.permanent (Matrix.ext fun i j ↦ ?_)
    simp [genericMatrix, M]
  rw [hperm]
  have hres := isProjection_permanent_of_affine_entries (S * S) M Finset.univ
    (by simp) (fun p hp ↦ absurd (Finset.mem_univ p) hp) (fun p _ ↦ hρ _)
  rw [Fintype.card_fin] at hres
  exact hres

end AffineToProjection

/-! ### Part 2: Homogeneous wire decomposition of an arithmetic program -/

section ProgramHomDecomp

variable {K : Type*} [CommSemiring K]

private theorem homogeneousComponent_mul_split {σ : Type*}
    (p q : MvPolynomial σ K) (r : ℕ) :
    homogeneousComponent r (p * q) =
      ∑ j ∈ range (r + 1), homogeneousComponent j p * homogeneousComponent (r - j) q := by
  classical
  ext e
  rw [coeff_homogeneousComponent, coeff_sum]
  by_cases her : e.degree = r
  · simp only [her, ↓reduceIte]
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (homogeneousComponent a p * homogeneousComponent b q).coeff e) r]
    rw [coeff_mul]
    simp_rw [coeff_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    have hdeg : x.1.degree + x.2.degree = r := by rw [← map_add, hx, her]
    rw [Finset.sum_eq_single (x.1.degree, x.2.degree)]
    · simp [coeff_homogeneousComponent]
    · intro j _ hjne
      simp only [coeff_homogeneousComponent]
      by_cases h1 : x.1.degree = j.1
      · have h2 : x.2.degree ≠ j.2 := fun h2 ↦ hjne (Prod.ext h1.symm h2.symm)
        simp [h1, h2]
      · simp [h1]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr hdeg) hnot
  · simp only [her, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    simp only [coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso
      apply her
      rw [← hx, map_add, h1, h2]
      omega
    · simp
    · simp
    · simp

private theorem homogeneousComponent_X_eq {σ : Type*} (i : σ) (r : ℕ) :
    homogeneousComponent r (X i : MvPolynomial σ K) = if r = 1 then X i else 0 := by
  classical
  ext e
  rw [coeff_homogeneousComponent]
  split_ifs with h1 h2 h2
  · rfl
  · rw [coeff_X, ite_eq_right]
    · simp
    · rintro rfl
      rw [Finsupp.degree_single] at h1
      exact h2 h1.symm
  · rw [coeff_X, ite_eq_right]
    rintro rfl
    rw [Finsupp.degree_single] at h1
    exact h1 h2.symm
  · simp

private theorem homogeneousComponent_C_eq {σ : Type*} (a : K) (r : ℕ) :
    homogeneousComponent r (C a : MvPolynomial σ K) = if r = 0 then C a else 0 := by
  classical
  ext e
  rw [coeff_homogeneousComponent]
  split_ifs with h1 h2 h2
  · rfl
  · rw [coeff_C, ite_eq_right]
    · simp
    · rintro rfl
      rw [map_zero] at h1
      exact h2 h1.symm
  · rw [coeff_C, ite_eq_right]
    rintro rfl
    rw [map_zero] at h1
    exact h1 h2.symm
  · simp

/-- The strict-split product associated with gate `g` of `prog` at degrees `(r₁, r - r₁)`:
`val(u_g)^{[r₁]} * val(v_g)^{[r - r₁]}` when gate `g` is a multiplication gate, and `0`
otherwise. -/
@[expose] noncomputable def mulGateProd {N s : ℕ} (prog : Program (arithSignature K) N s)
    (g : Fin s) (r r₁ : ℕ) : MvPolynomial (Fin N) K :=
  match prog.lines g with
  | ⟨.mul, ws⟩ =>
    homogeneousComponent r₁ (prog.trace (arithInterpretationWith K C) X (ws 0)) *
      homogeneousComponent (r - r₁) (prog.trace (arithInterpretationWith K C) X (ws 1))
  | _ => 0

/-- Evaluation of `mulGateProd` at a multiplication gate `prog.lines g = ⟨.mul, ws⟩`. -/
theorem mulGateProd_eq_of_line {N s : ℕ} {prog : Program (arithSignature K) N s}
    {g : Fin s} {ws : Fin 2 → Wire N s} (hL : prog.lines g = ⟨.mul, ws⟩) (r r₁ : ℕ) :
    mulGateProd prog g r r₁ =
      homogeneousComponent r₁ (prog.trace (arithInterpretationWith K C) X (ws 0)) *
        homogeneousComponent (r - r₁) (prog.trace (arithInterpretationWith K C) X (ws 1)) := by
  simp [mulGateProd, hL]

/-- Linear decomposition of every wire's homogeneous components in terms of degree-1 inputs and
strict-split multiplication gate products (eliminating all degree-0 scalar chains). -/
theorem exists_program_hom_decomp {N s : ℕ} (prog : Program (arithSignature K) N s) :
    ∃ (c0 : Wire N s → K) (α₁ : Wire N s → Fin N → K) (α : Wire N s → ℕ → Fin s → ℕ → K),
      (∀ w, homogeneousComponent 0 (prog.trace (arithInterpretationWith K C) X w) = C (c0 w)) ∧
      (∀ w, homogeneousComponent 1 (prog.trace (arithInterpretationWith K C) X w) =
        ∑ i : Fin N, C (α₁ w i) * X i) ∧
      (∀ w r g r₁, (prog.lines g).op ≠ .mul → α w r g r₁ = 0) ∧
      (∀ w r, 2 ≤ r →
        homogeneousComponent r (prog.trace (arithInterpretationWith K C) X w) =
          ∑ g : Fin s, ∑ r₁ ∈ Finset.Ico 1 r,
            C (α w r g r₁) * mulGateProd prog g r r₁) := by
  classical
  induction prog with
  | empty =>
    refine ⟨fun _ ↦ 0,
      fun w i ↦ match w with | .input j => if j = i then 1 else 0 | .gate g => g.elim0,
      fun _ _ g _ ↦ g.elim0, ?_, ?_, fun _ _ g ↦ g.elim0, ?_⟩
    · intro w
      cases w with
      | input j => simp [homogeneousComponent_X_eq]
      | gate g => exact g.elim0
    · intro w
      cases w with
      | input j =>
        simp only [Program.trace_input, homogeneousComponent_X_eq, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          have : j ≠ i := hij.symm
          simp [this]
        · intro hnot
          exact absurd (Finset.mem_univ j) hnot
      | gate g => exact g.elim0
    · intro w r hr
      cases w with
      | input j =>
        simp only [Program.trace_input, homogeneousComponent_X_eq, Finset.univ_eq_empty,
          Finset.sum_empty]
        rw [ite_eq_right (by omega)]
      | gate g => exact g.elim0
  | @gate s q line ih =>
    obtain ⟨c0, α₁, α, hc0, hα₁, hnonmul, hα⟩ := ih
    let valq : Wire N s → MvPolynomial (Fin N) K :=
      fun w ↦ q.trace (arithInterpretationWith K C) X w
    let val : Wire N (s + 1) → MvPolynomial (Fin N) K :=
      fun w ↦ (q.gate line).trace (arithInterpretationWith K C) X w
    have hval_cast : ∀ w : Wire N s, val w.castSucc = valq w :=
      fun w ↦ Program.trace_gate_castSucc q line (arithInterpretationWith K C) X w
    have hren_eq : (Wire.Renaming.castSucc (inputCount := N) (gateCount := s)).apply =
        Wire.castSucc := by
      funext w
      cases w <;> rfl
    have hline_cast : ∀ g : Fin s, (q.gate line).lines g.castSucc =
        (q.lines g).mapWires Wire.castSucc :=
      fun g ↦ by rw [Program.lines_gate_castSucc, hren_eq]
    have hline_last : (q.gate line).lines (Fin.last s) = line.mapWires Wire.castSucc := by
      rw [Program.lines_gate_last, hren_eq]
    have hmgp_cast : ∀ (g : Fin s) (r r₁ : ℕ),
        mulGateProd (q.gate line) g.castSucc r r₁ = mulGateProd q g r r₁ := by
      intro g r r₁
      simp only [mulGateProd, hline_cast g]
      rcases hLg : q.lines g with ⟨op, ws⟩
      cases op with
      | add => rfl
      | const a => rfl
      | mul =>
        simp only [Line.mapWires, Function.comp_apply]
        rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
    rcases line with ⟨op, ws⟩
    cases op with
    | const a =>
      let c0' : Wire N (s + 1) → K :=
        fun w ↦ match w with
          | .input i => c0 (.input i)
          | .gate g => Fin.lastCases a (fun g' ↦ c0 (.gate g')) g
      let α₁' : Wire N (s + 1) → Fin N → K :=
        fun w i ↦ match w with
          | .input j => α₁ (.input j) i
          | .gate g => Fin.lastCases 0 (fun g' ↦ α₁ (.gate g') i) g
      let α' : Wire N (s + 1) → ℕ → Fin (s + 1) → ℕ → K :=
        fun w r g r₁ ↦
          Fin.lastCases 0
            (fun g' ↦ match w with
              | .input j => α (.input j) r g' r₁
              | .gate u => Fin.lastCases 0 (fun u' ↦ α (.gate u') r g' r₁) u) g
      refine ⟨c0', α₁', α', ?_, ?_, ?_, ?_⟩
      · intro w
        cases w with
        | input i => simpa [c0'] using hc0 (.input i)
        | gate g =>
          refine Fin.lastCases ?_ (fun g' ↦ ?_) g
          · change homogeneousComponent 0 ((q.gate ⟨.const a, ws⟩).eval _ X (Fin.last s)) = _
            rw [Program.eval_gate_last]
            simp [c0', Line.eval, homogeneousComponent_C_eq]
          · simpa [c0', hval_cast (.gate g')] using hc0 (.gate g')
      · intro w
        cases w with
        | input i => simpa [α₁'] using hα₁ (.input i)
        | gate g =>
          refine Fin.lastCases ?_ (fun g' ↦ ?_) g
          · change homogeneousComponent 1 ((q.gate ⟨.const a, ws⟩).eval _ X (Fin.last s)) = _
            rw [Program.eval_gate_last]
            simp [α₁', Line.eval, homogeneousComponent_C_eq]
          · simpa [α₁', hval_cast (.gate g')] using hα₁ (.gate g')
      · intro w r g r₁
        refine Fin.lastCases (fun _ ↦ by simp [α']) (fun g' hop ↦ ?_) g
        have hop' : (q.lines g').op ≠ .mul := by
          simpa [hline_cast g', Line.mapWires] using hop
        cases w with
        | input j => simpa [α'] using hnonmul (.input j) r g' r₁ hop'
        | gate u =>
          refine Fin.lastCases (by simp [α']) (fun u' ↦ ?_) u
          simpa [α'] using hnonmul (.gate u') r g' r₁ hop'
      · intro w r hr
        rw [Fin.sum_univ_castSucc]
        simp only [α', Fin.lastCases_last, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
          Fin.lastCases_castSucc, hmgp_cast]
        cases w with
        | input j => simpa using hα (.input j) r hr
        | gate u =>
          refine Fin.lastCases ?_ (fun u' ↦ ?_) u
          · change homogeneousComponent r ((q.gate ⟨.const a, ws⟩).eval _ X (Fin.last s)) = _
            rw [Program.eval_gate_last]
            simp [Line.eval, homogeneousComponent_C_eq, show r ≠ 0 by omega]
          · simpa [hval_cast (.gate u')] using hα (.gate u') r hr
    | add =>
      let c0' : Wire N (s + 1) → K :=
        fun w ↦ match w with
          | .input i => c0 (.input i)
          | .gate g => Fin.lastCases (c0 (ws 0) + c0 (ws 1)) (fun g' ↦ c0 (.gate g')) g
      let α₁' : Wire N (s + 1) → Fin N → K :=
        fun w i ↦ match w with
          | .input j => α₁ (.input j) i
          | .gate g => Fin.lastCases (α₁ (ws 0) i + α₁ (ws 1) i) (fun g' ↦ α₁ (.gate g') i) g
      let α' : Wire N (s + 1) → ℕ → Fin (s + 1) → ℕ → K :=
        fun w r g r₁ ↦
          Fin.lastCases 0
            (fun g' ↦ match w with
              | .input j => α (.input j) r g' r₁
              | .gate u => Fin.lastCases (α (ws 0) r g' r₁ + α (ws 1) r g' r₁)
                  (fun u' ↦ α (.gate u') r g' r₁) u) g
      have hlast_val : val (.gate (Fin.last s)) = valq (ws 0) + valq (ws 1) := by
        change (q.gate ⟨.add, ws⟩).eval (arithInterpretationWith K C) X (Fin.last s) = _
        rw [Program.eval_gate_last]
        rfl
      refine ⟨c0', α₁', α', ?_, ?_, ?_, ?_⟩
      · intro w
        cases w with
        | input i => simpa [c0'] using hc0 (.input i)
        | gate g =>
          refine Fin.lastCases ?_ (fun g' ↦ ?_) g
          · change homogeneousComponent 0 (val (.gate (Fin.last s))) = _
            rw [hlast_val, map_add, hc0 (ws 0), hc0 (ws 1)]
            simp [c0']
          · simpa [c0', hval_cast (.gate g')] using hc0 (.gate g')
      · intro w
        cases w with
        | input i => simpa [α₁'] using hα₁ (.input i)
        | gate g =>
          refine Fin.lastCases ?_ (fun g' ↦ ?_) g
          · change homogeneousComponent 1 (val (.gate (Fin.last s))) = _
            rw [hlast_val, map_add, hα₁ (ws 0), hα₁ (ws 1), ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [α₁', Fin.lastCases_last, map_add, add_mul]
          · simpa [α₁', hval_cast (.gate g')] using hα₁ (.gate g')
      · intro w r g r₁
        refine Fin.lastCases (fun _ ↦ by simp [α']) (fun g' hop ↦ ?_) g
        have hop' : (q.lines g').op ≠ .mul := by
          simpa [hline_cast g', Line.mapWires] using hop
        cases w with
        | input j => simpa [α'] using hnonmul (.input j) r g' r₁ hop'
        | gate u =>
          refine Fin.lastCases ?_ (fun u' ↦ ?_) u
          · simp [α', hnonmul (ws 0) r g' r₁ hop', hnonmul (ws 1) r g' r₁ hop']
          · simpa [α'] using hnonmul (.gate u') r g' r₁ hop'
      · intro w r hr
        rw [Fin.sum_univ_castSucc]
        simp only [α', Fin.lastCases_last, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
          Fin.lastCases_castSucc, hmgp_cast]
        cases w with
        | input j => simpa using hα (.input j) r hr
        | gate u =>
          refine Fin.lastCases ?_ (fun u' ↦ ?_) u
          · change homogeneousComponent r (val (.gate (Fin.last s))) = _
            rw [hlast_val, map_add, hα (ws 0) r hr, hα (ws 1) r hr, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun g' _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
            simp only [Fin.lastCases_last, map_add, add_mul]
          · simpa [hval_cast (.gate u')] using hα (.gate u') r hr
    | mul =>
      let c0' : Wire N (s + 1) → K :=
        fun w ↦ match w with
          | .input i => c0 (.input i)
          | .gate g => Fin.lastCases (c0 (ws 0) * c0 (ws 1)) (fun g' ↦ c0 (.gate g')) g
      let α₁' : Wire N (s + 1) → Fin N → K :=
        fun w i ↦ match w with
          | .input j => α₁ (.input j) i
          | .gate g => Fin.lastCases (c0 (ws 0) * α₁ (ws 1) i + c0 (ws 1) * α₁ (ws 0) i)
              (fun g' ↦ α₁ (.gate g') i) g
      let α' : Wire N (s + 1) → ℕ → Fin (s + 1) → ℕ → K :=
        fun w r g r₁ ↦
          Fin.lastCases
            (match w with
              | .input _ => 0
              | .gate u => Fin.lastCases 1 (fun _ ↦ 0) u)
            (fun g' ↦ match w with
              | .input j => α (.input j) r g' r₁
              | .gate u => Fin.lastCases
                  (c0 (ws 0) * α (ws 1) r g' r₁ + c0 (ws 1) * α (ws 0) r g' r₁)
                  (fun u' ↦ α (.gate u') r g' r₁) u) g
      have hlast_val : val (.gate (Fin.last s)) = valq (ws 0) * valq (ws 1) := by
        change (q.gate ⟨.mul, ws⟩).eval (arithInterpretationWith K C) X (Fin.last s) = _
        rw [Program.eval_gate_last]
        rfl
      have hmgp_last : ∀ (r r₁ : ℕ),
          mulGateProd (q.gate ⟨.mul, ws⟩) (Fin.last s) r r₁ =
            homogeneousComponent r₁ (valq (ws 0)) *
              homogeneousComponent (r - r₁) (valq (ws 1)) := by
        intro r r₁
        simp only [mulGateProd, hline_last, Line.mapWires, Function.comp_apply]
        rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
      refine ⟨c0', α₁', α', ?_, ?_, ?_, ?_⟩
      · intro w
        cases w with
        | input i => simpa [c0'] using hc0 (.input i)
        | gate g =>
          refine Fin.lastCases ?_ (fun g' ↦ ?_) g
          · change homogeneousComponent 0 (val (.gate (Fin.last s))) = _
            rw [hlast_val, homogeneousComponent_mul_split, Finset.sum_range_one, Nat.sub_zero,
              hc0 (ws 0), hc0 (ws 1)]
            simp [c0']
          · simpa [c0', hval_cast (.gate g')] using hc0 (.gate g')
      · intro w
        cases w with
        | input i => simpa [α₁'] using hα₁ (.input i)
        | gate g =>
          refine Fin.lastCases ?_ (fun g' ↦ ?_) g
          · change homogeneousComponent 1 (val (.gate (Fin.last s))) = _
            rw [hlast_val, homogeneousComponent_mul_split, Finset.sum_range_succ,
              Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, hc0 (ws 0), hc0 (ws 1),
              hα₁ (ws 0), hα₁ (ws 1), Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [α₁', Fin.lastCases_last, map_add, map_mul]
            ring
          · simpa [α₁', hval_cast (.gate g')] using hα₁ (.gate g')
      · intro w r g r₁
        refine Fin.lastCases ?_ (fun g' hop ↦ ?_) g
        · intro hop
          exfalso
          exact hop (by simp [hline_last, Line.mapWires])
        · have hop' : (q.lines g').op ≠ .mul := by
            simpa [hline_cast g', Line.mapWires] using hop
          cases w with
          | input j => simpa [α'] using hnonmul (.input j) r g' r₁ hop'
          | gate u =>
            refine Fin.lastCases ?_ (fun u' ↦ ?_) u
            · simp [α', hnonmul (ws 0) r g' r₁ hop', hnonmul (ws 1) r g' r₁ hop']
            · simpa [α'] using hnonmul (.gate u') r g' r₁ hop'
      · intro w r hr
        rw [Fin.sum_univ_castSucc]
        cases w with
        | input j =>
          simp only [α', Fin.lastCases_last, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
            Fin.lastCases_castSucc, hmgp_cast]
          simpa using hα (.input j) r hr
        | gate u =>
          refine Fin.lastCases ?_ (fun u' ↦ ?_) u
          · change homogeneousComponent r (val (.gate (Fin.last s))) = _
            rw [hlast_val, homogeneousComponent_mul_split, Finset.sum_range_succ]
            have hIco : ∑ j ∈ range (r - 1),
                homogeneousComponent (j + 1) (valq (ws 0)) *
                  homogeneousComponent (r - (j + 1)) (valq (ws 1)) =
                ∑ r₁ ∈ Finset.Ico 1 r,
                  homogeneousComponent r₁ (valq (ws 0)) *
                    homogeneousComponent (r - r₁) (valq (ws 1)) := by
              refine Finset.sum_nbij (· + 1)
                (fun j hj ↦ Finset.mem_Ico.mpr
                  ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
                (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
                (fun r₁ hr₁ ↦ ⟨r₁ - 1, Finset.mem_range.mpr
                  (by have := Finset.mem_Ico.mp hr₁; omega),
                  by have := Finset.mem_Ico.mp hr₁; change r₁ - 1 + 1 = r₁; omega⟩)
                (fun _ _ ↦ rfl)
            have hr_eq : r - 1 + 1 = r := by omega
            have hmid : ∑ x ∈ range r,
                homogeneousComponent x (valq (ws 0)) * homogeneousComponent (r - x) (valq (ws 1)) =
                (∑ r₁ ∈ Finset.Ico 1 r,
                  homogeneousComponent r₁ (valq (ws 0)) *
                    homogeneousComponent (r - r₁) (valq (ws 1))) +
                homogeneousComponent 0 (valq (ws 0)) * homogeneousComponent r (valq (ws 1)) := by
              rw [← hr_eq, Finset.sum_range_succ', hr_eq, Nat.sub_zero, hIco]
            rw [hmid, Nat.sub_self, hc0 (ws 0), hc0 (ws 1), hα (ws 0) r hr, hα (ws 1) r hr]
            simp only [α', Fin.lastCases_last, Fin.lastCases_castSucc, hmgp_cast, hmgp_last,
              map_one, one_mul]
            have hsum_comb :
                C (c0 (ws 0)) * (∑ g' : Fin s, ∑ r₁ ∈ Finset.Ico 1 r,
                    C (α (ws 1) r g' r₁) * mulGateProd q g' r r₁) +
                (∑ g' : Fin s, ∑ r₁ ∈ Finset.Ico 1 r,
                    C (α (ws 0) r g' r₁) * mulGateProd q g' r r₁) * C (c0 (ws 1)) =
                ∑ g' : Fin s, ∑ r₁ ∈ Finset.Ico 1 r,
                  C (c0 (ws 0) * α (ws 1) r g' r₁ + c0 (ws 1) * α (ws 0) r g' r₁) *
                    mulGateProd q g' r r₁ := by
              rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun g' _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
              simp only [map_add, map_mul]
              ring
            calc
              (∑ r₁ ∈ Finset.Ico 1 r,
                  homogeneousComponent r₁ (valq (ws 0)) *
                    homogeneousComponent (r - r₁) (valq (ws 1))) +
                  C (c0 (ws 0)) * (∑ g' : Fin s, ∑ r₁ ∈ Finset.Ico 1 r,
                    C (α (ws 1) r g' r₁) * mulGateProd q g' r r₁) +
                  (∑ g' : Fin s, ∑ r₁ ∈ Finset.Ico 1 r,
                    C (α (ws 0) r g' r₁) * mulGateProd q g' r r₁) * C (c0 (ws 1))
                  = (C (c0 (ws 0)) * (∑ g' : Fin s, ∑ r₁ ∈ Finset.Ico 1 r,
                      C (α (ws 1) r g' r₁) * mulGateProd q g' r r₁) +
                    (∑ g' : Fin s, ∑ r₁ ∈ Finset.Ico 1 r,
                      C (α (ws 0) r g' r₁) * mulGateProd q g' r r₁) * C (c0 (ws 1))) +
                    ∑ r₁ ∈ Finset.Ico 1 r,
                      homogeneousComponent r₁ (valq (ws 0)) *
                        homogeneousComponent (r - r₁) (valq (ws 1)) := by ring
              _ = _ := by rw [hsum_comb]
          · simp only [α', Fin.lastCases_last, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
              Fin.lastCases_castSucc, hmgp_cast]
            simpa [hval_cast (.gate u')] using hα (.gate u') r hr

end ProgramHomDecomp

end CslibFrontier.Computability.Circuit.Arithmetic
