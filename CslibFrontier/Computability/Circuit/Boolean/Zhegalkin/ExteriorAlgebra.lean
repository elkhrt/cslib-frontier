module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Exterior Top-Degree Bookkeeping and Alternating Matrices over `𝔽₂`

This module formalizes the exterior wedge product `wedge`, top-degree product identities,
Boolean degree-lowering contraction `contraction`, alternating matrices `altMatrix`,
alternating rank `altRank`, alternating support `altSupp`, vanishing of wedge squares (`G ∧ G = 0`
in characteristic two), rank-four support inclusion, and
linear-annihilator characterization of two-forms over `𝔽₂`.

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF.wedge`: exterior wedge product on
  `BoolANF ι`.
* `CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF.contraction`: degree-lowering
  contraction `κ_G(N) = π₂(N·G)`.
* `CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF.altMatrix`, `altRank`, `altSupp`,
  `IsDecomposable`,
  `wedgeWithSubspace`, `wedgeTwoSubspace`: alternating-matrix geometry of two-forms.

## Main results

* `CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF.wedge_self_eq_zero`: vanishing of
  wedge squares in characteristic two.
* `CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF.homogPart_mul_top`: top-degree
  product equals wedge.
* `CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.BoolANF.rank_four_support`: rank-four
  support inclusion.
* `BoolANF.exists_eq_wedge_of_wedge_linForm_eq_zero`:
  linear annihilator factorization and rank-`≥ 4` wedge injectivity.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean.Zhegalkin

open Finset
open scoped Matrix

namespace BoolANF

section WedgeProduct

variable {ι : Type*}

private theorem zmod2_add_self' (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private theorem zmod2_eq_one_of_ne_zero' {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  revert a ha; decide

private theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b h; decide

/-- Exterior wedge product `f ∧ g` on `BoolANF ι` (disjoint union convolution over `𝔽₂`). -/
def wedge [DecidableEq ι] : BoolANF ι →ₗ[ZMod 2] BoolANF ι →ₗ[ZMod 2] BoolANF ι where
  toFun f :=
    { toFun := fun g ↦ ⟨fun S ↦ ∑ T ∈ S.powerset, f.coeff T * g.coeff (S \ T)⟩
      map_add' := fun g₁ g₂ ↦ by
        ext S
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by
        ext S
        simp only [smul_coeff, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        ring }
  map_add' f₁ f₂ := by
    ext g S
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    ext g S
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_coeff,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    ring

/-- Coefficient formula for `wedge f g`. -/
theorem wedge_coeff [DecidableEq ι] (f g : BoolANF ι) (S : Finset ι) :
    (wedge f g).coeff S = ∑ T ∈ S.powerset, f.coeff T * g.coeff (S \ T) := by
  rfl

/-- The exterior wedge product over `𝔽₂` is commutative. -/
theorem wedge_comm [DecidableEq ι] (f g : BoolANF ι) : wedge f g = wedge g f := by
  ext S
  rw [wedge_coeff, wedge_coeff]
  refine Finset.sum_nbij' (fun T ↦ S \ T) (fun T ↦ S \ T) ?_ ?_ ?_ ?_ ?_
  · intro T _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro T _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro T hT
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)
  · intro T hT
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)
  · intro T hT
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT), mul_comm]

/-- The exterior wedge product is associative. -/
theorem wedge_assoc [DecidableEq ι] (f g h : BoolANF ι) :
    wedge (wedge f g) h = wedge f (wedge g h) := by
  ext S
  simp only [wedge_coeff, Finset.sum_mul, Finset.mul_sum]
  have hlhs :
      (∑ x ∈ S.powerset, ∑ i ∈ x.powerset, f.coeff i * g.coeff (x \ i) * h.coeff (S \ x)) =
      ∑ p ∈ S.powerset.sigma Finset.powerset,
        f.coeff p.2 * g.coeff (p.1 \ p.2) * h.coeff (S \ p.1) :=
    Finset.sum_sigma' S.powerset Finset.powerset
      (fun x i ↦ f.coeff i * g.coeff (x \ i) * h.coeff (S \ x))
  have hrhs :
      (∑ x ∈ S.powerset, ∑ i ∈ (S \ x).powerset, f.coeff x * (g.coeff i * h.coeff ((S \ x) \ i))) =
      ∑ q ∈ S.powerset.sigma (fun A ↦ (S \ A).powerset),
        f.coeff q.1 * (g.coeff q.2 * h.coeff ((S \ q.1) \ q.2)) :=
    Finset.sum_sigma' S.powerset (fun A ↦ (S \ A).powerset)
      (fun x i ↦ f.coeff x * (g.coeff i * h.coeff ((S \ x) \ i)))
  rw [hlhs, hrhs]
  refine Finset.sum_nbij'
    (fun p : (T : Finset ι) × Finset ι ↦ (⟨p.2, p.1 \ p.2⟩ : (A : Finset ι) × Finset ι))
    (fun q : (A : Finset ι) × Finset ι ↦ (⟨q.1 ∪ q.2, q.1⟩ : (T : Finset ι) × Finset ι))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hp ⊢
    refine ⟨hp.2.trans hp.1, ?_⟩
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    exact ⟨hp.1 hx.1, hx.2⟩
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hq ⊢
    exact ⟨Finset.union_subset hq.1 (hq.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hp
    refine Sigma.ext (Finset.union_sdiff_of_subset hp.2) (heq_of_eq rfl)
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hq
    have hdisj : Disjoint q.1 q.2 :=
      Disjoint.mono_right hq.2 disjoint_sdiff_self_right
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact Finset.union_sdiff_cancel_left hdisj
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hp
    have hsdiff : (S \ p.2) \ (p.1 \ p.2) = S \ p.1 := by
      ext x
      simp only [Finset.mem_sdiff]
      tauto
    rw [hsdiff, mul_assoc]

/-- Wedge of two squarefree monomials is their union when disjoint, and `0` otherwise. -/
theorem wedge_monomial [DecidableEq ι] (S T : Finset ι) :
    wedge (monomial S) (monomial T) = if Disjoint S T then monomial (S ∪ T) else 0 := by
  ext U
  rw [wedge_coeff]
  by_cases hD : Disjoint S T
  · simp only [hD, ↓reduceIte, monomial_coeff]
    by_cases hU : U = S ∪ T
    · subst hU
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single S]
      · simp [Finset.union_sdiff_cancel_left hD]
      · intro A _ hAS
        simp [hAS]
      · intro hnot
        exact absurd (Finset.mem_powerset.mpr Finset.subset_union_left) hnot
    · simp only [hU, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro A hA
      by_cases hAS : A = S
      · subst hAS
        have hne : U \ A ≠ T := by
          intro heq
          apply hU
          have hsub := Finset.mem_powerset.mp hA
          rw [← heq, Finset.union_sdiff_of_subset hsub]
        simp [hne]
      · simp [hAS]
  · simp only [hD, ↓reduceIte, zero_coeff]
    apply Finset.sum_eq_zero
    intro A hA
    by_cases hAS : A = S
    · subst hAS
      have hne : U \ A ≠ T := fun heq ↦ hD (heq ▸ disjoint_sdiff_self_right)
      simp [hne]
    · simp [hAS]

/-- Wedge square vanishes in characteristic two:
for every `f : BoolANF ι` with zero constant term (in particular every `2`-form `G ∈ Λ² L`),
`wedge f f = 0`. -/
theorem wedge_self_eq_zero [DecidableEq ι] {f : BoolANF ι} (hf0 : f.coeff ∅ = 0) :
    wedge f f = 0 := by
  ext S
  rw [wedge_coeff, zero_coeff]
  by_cases hS : S = ∅
  · subst hS
    simp [hf0]
  · have hpair : ∀ T ∈ S.powerset, S \ T ≠ T := by
      intro T hT heq
      apply hS
      have h1 : T ∩ (S \ T) = ∅ := Finset.inter_sdiff_self T S
      rw [heq, Finset.inter_self] at h1
      rw [h1, Finset.sdiff_empty] at heq
      exact heq
    have h2 : ∀ (A : Finset (Finset ι)),
        (∀ T ∈ A, S \ T ∈ A) → (∀ T ∈ A, T ⊆ S) → (∀ T ∈ A, S \ T ≠ T) →
        ∑ T ∈ A, f.coeff T * f.coeff (S \ T) = 0 := by
      intro A
      induction hcard : A.card using Nat.strong_induction_on generalizing A with
      | _ n ih =>
        intro hcl hsub hneq
        rcases A.eq_empty_or_nonempty with rfl | ⟨T, hTA⟩
        · simp
        · let B := (A.erase T).erase (S \ T)
          have hST : S \ T ∈ A := hcl T hTA
          have hneT : S \ T ≠ T := hneq T hTA
          have hST_mem : S \ T ∈ A.erase T := Finset.mem_erase.mpr ⟨hneT, hST⟩
          have hAeq : A = insert T (insert (S \ T) B) := by
            ext X
            simp only [B, Finset.mem_insert, Finset.mem_erase]
            constructor
            · intro hX
              by_cases h1 : X = T
              · exact Or.inl h1
              · by_cases h2' : X = S \ T
                · exact Or.inr (Or.inl h2')
                · exact Or.inr (Or.inr ⟨h2', h1, hX⟩)
            · rintro (rfl | rfl | ⟨_, _, hX⟩)
              · exact hTA
              · exact hST
              · exact hX
          have hBcard : B.card < n := by
            have h1 : B.card < (A.erase T).card := Finset.card_erase_lt_of_mem hST_mem
            have h2' : (A.erase T).card < A.card := Finset.card_erase_lt_of_mem hTA
            omega
          have hBsum : ∑ X ∈ B, f.coeff X * f.coeff (S \ X) = 0 := by
            refine ih B.card hBcard B rfl ?_ ?_ ?_
            · intro X hXB
              have hX := (Finset.mem_erase.mp (Finset.mem_erase.mp hXB).2).2
              have hXneST : X ≠ S \ T := (Finset.mem_erase.mp hXB).1
              have hXneT : X ≠ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hXB).2).1
              have hSXneT : S \ X ≠ T := fun heq ↦
                hXneST (by rw [← heq, Finset.sdiff_sdiff_eq_self (hsub X hX)])
              have hSXneST : S \ X ≠ S \ T := fun heq ↦
                hXneT (by
                  have := congr_arg (fun U ↦ S \ U) heq
                  rwa [Finset.sdiff_sdiff_eq_self (hsub X hX),
                    Finset.sdiff_sdiff_eq_self (hsub T hTA)] at this)
              exact Finset.mem_erase.mpr ⟨hSXneST, Finset.mem_erase.mpr ⟨hSXneT, hcl X hX⟩⟩
            · intro X hXB
              exact hsub X (Finset.mem_erase.mp (Finset.mem_erase.mp hXB).2).2
            · intro X hXB
              exact hneq X (Finset.mem_erase.mp (Finset.mem_erase.mp hXB).2).2
          have hTnot : T ∉ insert (S \ T) B := by
            simp only [B, Finset.mem_insert, Finset.mem_erase, not_or]
            exact ⟨hneT.symm, fun h ↦ h.2.1 rfl⟩
          have hSTnot : S \ T ∉ B := by simp [B]
          rw [hAeq, Finset.sum_insert hTnot, Finset.sum_insert hSTnot, hBsum, add_zero]
          rw [Finset.sdiff_sdiff_eq_self (hsub T hTA), mul_comm (f.coeff (S \ T))]
          exact zmod2_add_self' _
    exact h2 S.powerset
      (fun T _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun T hT ↦ Finset.mem_powerset.mp hT)
      hpair

/-- Wedge of homogeneous forms of degrees `p` and `q` is homogeneous of degree `p + q`. -/
theorem wedge_mem_homogSpace [DecidableEq ι] {p q : ℕ} {f g : BoolANF ι}
    (hf : f ∈ homogSpace ι p) (hg : g ∈ homogSpace ι q) :
    wedge f g ∈ homogSpace ι (p + q) := by
  rw [mem_homogSpace_iff]
  intro S hS
  rw [wedge_coeff]
  apply Finset.sum_eq_zero
  intro T hT
  by_cases hp : T.card = p
  · have hq : (S \ T).card ≠ q := by
      have hsub := Finset.mem_powerset.mp hT
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      omega
    simp [(mem_homogSpace_iff.mp hg) _ hq]
  · simp [(mem_homogSpace_iff.mp hf) _ hp]

/-- Top homogeneous component of a Boolean product is the exterior wedge of top components. -/
theorem homogPart_mul_top [DecidableEq ι] {p q : ℕ} {f g : BoolANF ι}
    (hf : f ∈ degLe ι p) (hg : g ∈ degLe ι q) :
    homogPart (p + q) (f * g) = wedge (homogPart p f) (homogPart q g) := by
  ext S
  rw [homogPart_coeff, wedge_coeff]
  by_cases hS : S.card = p + q
  · simp only [hS, ↓reduceIte, mul_coeff]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hsub := Finset.mem_powerset.mp hT
    have hcardST := Finset.card_sdiff_add_card_eq_card hsub
    by_cases hTp : T.card = p
    · have hSTq : (S \ T).card = q := by omega
      simp only [homogPart_coeff, hTp, hSTq, ↓reduceIte]
      congr 1
      rw [Finset.sum_eq_single ∅]
      · simp
      · intro W hW hWne
        have hWpos : 0 < W.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hWne)
        have hdisj : Disjoint (S \ T) W :=
          Disjoint.mono_right (Finset.mem_powerset.mp hW) disjoint_sdiff_self_left
        have hgt : q < ((S \ T) ∪ W).card := by
          rw [Finset.card_union_of_disjoint hdisj]
          omega
        exact (mem_degLe_iff.mp hg) _ hgt
      · intro hnot
        exact absurd (Finset.empty_mem_powerset T) hnot
    · simp only [homogPart_coeff, hTp, ↓reduceIte, zero_mul]
      by_cases hgt : p < T.card
      · simp [(mem_degLe_iff.mp hf) T hgt]
      · have hSTgt : q < (S \ T).card := by omega
        have hzero : ∑ W ∈ T.powerset, g.coeff ((S \ T) ∪ W) = 0 := by
          apply Finset.sum_eq_zero
          intro W _
          have hle : (S \ T).card ≤ ((S \ T) ∪ W).card :=
            Finset.card_le_card Finset.subset_union_left
          exact (mem_degLe_iff.mp hg) _ (lt_of_lt_of_le hSTgt hle)
        simp [hzero]
  · simp only [hS, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro T hT
    by_cases hTp : T.card = p
    · have hSTq : (S \ T).card ≠ q := by
        have hcardST := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hT)
        omega
      simp [homogPart_coeff, hTp, hSTq]
    · simp [homogPart_coeff, hTp]

/-- Quadratic part of a product of two linear forms is their wedge product. -/
theorem quadPart_mul_lin [DecidableEq ι] {ℓ m : BoolANF ι}
    (hℓ : ℓ ∈ linSpace ι) (hm : m ∈ linSpace ι) :
    quadPart (ℓ * m) = wedge ℓ m := by
  have h := homogPart_mul_top (homogSpace_le_degLe 1 hℓ) (homogSpace_le_degLe 1 hm)
  rwa [homogPart_eq_self_of_mem hℓ, homogPart_eq_self_of_mem hm] at h

/-- Cubic part of the product of a linear form and a quadratic form is their wedge product. -/
theorem homogPart_three_mul_lin_quad [DecidableEq ι] {ℓ Q : BoolANF ι}
    (hℓ : ℓ ∈ linSpace ι) (hQ : Q ∈ homogSpace ι 2) :
    homogPart 3 (ℓ * Q) = wedge ℓ Q := by
  have h := homogPart_mul_top (homogSpace_le_degLe 1 hℓ) (homogSpace_le_degLe 2 hQ)
  rwa [homogPart_eq_self_of_mem hℓ, homogPart_eq_self_of_mem hQ] at h

/-- Quartic part of the product of two quadratic forms is their wedge product. -/
theorem homogPart_four_mul_quad [DecidableEq ι] {Q C : BoolANF ι}
    (hQ : Q ∈ homogSpace ι 2) (hC : C ∈ homogSpace ι 2) :
    homogPart 4 (Q * C) = wedge Q C := by
  have h := homogPart_mul_top (homogSpace_le_degLe 2 hQ) (homogSpace_le_degLe 2 hC)
  rwa [homogPart_eq_self_of_mem hQ, homogPart_eq_self_of_mem hC] at h

/-- The Boolean degree-lowering contraction `κ_G(N) = π₂(N · G)`. -/
def contraction [DecidableEq ι] (G N : BoolANF ι) : BoolANF ι := quadPart (N * G)

/-- Explicit coefficient formula for `wedge (linForm u) (linForm v)` on pairs `{i, j}`. -/
theorem wedge_linForm_coeff [DecidableEq ι] (u v : ι → ZMod 2) {i j : ι} (hij : i ≠ j) :
    (wedge (linForm u) (linForm v)).coeff {i, j} = u i * v j + u j * v i := by
  rw [wedge_coeff]
  have hpow : ({i, j} : Finset ι).powerset = {∅, {i}, {j}, {i, j}} := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hT
      by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
      · right; right; right
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hx ↦ by simpa using hT hx, fun hx ↦ by rcases hx with rfl | rfl <;> assumption⟩
      · right; left
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ by
          have := hT hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · rfl
          · exact absurd hx hj, fun hx ↦ hx ▸ hi⟩
      · right; right; left
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ by
          have := hT hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact absurd hx hi
          · rfl, fun hx ↦ hx ▸ hj⟩
      · left
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have := hT hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hi hx
        · exact hj hx
    · rintro (rfl | rfl | rfl | rfl)
      · exact Finset.empty_subset _
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i {j})
      · exact Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      · exact Finset.Subset.rfl
  rw [hpow]
  have h01 : (∅ : Finset ι) ∉ ({({i} : Finset ι), {j}, {i, j}} : Finset (Finset ι)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(Finset.singleton_ne_empty i).symm, (Finset.singleton_ne_empty j).symm,
      (Finset.insert_ne_empty i {j}).symm⟩
  have h12 : ({i} : Finset ι) ∉ ({({j} : Finset ι), {i, j}} : Finset (Finset ι)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ hij (Finset.singleton_injective h), fun h ↦ ?_⟩
    have hj : j ∈ ({i} : Finset ι) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    exact hij (Finset.mem_singleton.mp hj).symm
  have h23 : ({j} : Finset ι) ∉ ({({i, j} : Finset ι)} : Finset (Finset ι)) := by
    simp only [Finset.mem_singleton]
    intro h
    have hi : i ∈ ({j} : Finset ι) := h ▸ Finset.mem_insert_self i {j}
    exact hij (Finset.mem_singleton.mp hi)
  rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
  have hs1 : ({i, j} : Finset ι) \ {i} = {j} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hne⟩
      · exact absurd rfl hne
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hij.symm⟩
  have hs2 : ({i, j} : Finset ι) \ {j} = {i} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hne⟩
      · rfl
      · exact absurd rfl hne
    · rintro rfl
      exact ⟨Or.inl rfl, hij⟩
  have hcard2 : ({i, j} : Finset ι).card = 2 := Finset.card_pair hij
  have hcard2_ne : ({i, j} : Finset ι).card ≠ 1 := by omega
  simp [hs1, hs2, linForm_coeff_singleton, linForm_coeff_of_card_ne_one, hcard2_ne]

/-- Explicit coefficient formula for `wedge (linForm v) q` on a triple `{a, b, c}` for a
`2`-form `q ∈ homogSpace ι 2`. -/
theorem wedge_linForm_quad_coeff [DecidableEq ι] (v : ι → ZMod 2) {q : BoolANF ι}
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (wedge (linForm v) q).coeff {a, b, c} =
      v a * q.coeff {b, c} + v b * q.coeff {a, c} + v c * q.coeff {a, b} := by
  rw [wedge_coeff]
  let S : Finset ι := {a, b, c}
  have hsub : ({({a} : Finset ι), {b}, {c}} : Finset (Finset ι)) ⊆ S.powerset := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rw [Finset.mem_powerset]
    rcases hT with rfl | rfl | rfl
    · exact Finset.singleton_subset_iff.mpr (by simp [S])
    · exact Finset.singleton_subset_iff.mpr (by simp [S])
    · exact Finset.singleton_subset_iff.mpr (by simp [S])
  rw [← Finset.sum_subset hsub]
  · have h1 : ({a} : Finset ι) ∉ ({({b} : Finset ι), {c}} : Finset (Finset ι)) := by
      simp [hab, hac]
    have h2 : ({b} : Finset ι) ∉ ({({c} : Finset ι)} : Finset (Finset ι)) := by
      simp [hbc]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    have hsa : S \ {a} = {b, c} := by
      ext x; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hab.symm⟩
        · exact ⟨Or.inr (Or.inr rfl), hac.symm⟩
    have hsb : S \ {b} = {a, c} := by
      ext x; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact absurd rfl hne
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hab⟩
        · exact ⟨Or.inr (Or.inr rfl), hbc.symm⟩
    have hsc : S \ {c} = {a, b} := by
      ext x; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hne
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hac⟩
        · exact ⟨Or.inr (Or.inl rfl), hbc⟩
    rw [hsa, hsb, hsc, linForm_coeff_singleton, linForm_coeff_singleton, linForm_coeff_singleton]
    ring
  · intro T hT hnot
    by_cases h1 : T.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      have hxS : x ∈ S := Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hT)
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
      exfalso
      apply hnot
      rcases hxS with rfl | rfl | rfl <;> simp
    · simp [linForm_coeff_of_card_ne_one _ h1]

end WedgeProduct

section AlternatingMatrix

variable {ι : Type*}

/-- The alternating matrix over `𝔽₂` attached to the quadratic part of `q : BoolANF ι`. -/
def altMatrix [DecidableEq ι] (q : BoolANF ι) : Matrix ι ι (ZMod 2) :=
  Matrix.of fun i j ↦ if i = j then 0 else q.coeff {i, j}

@[simp] theorem altMatrix_apply [DecidableEq ι] (q : BoolANF ι) (i j : ι) :
    altMatrix q i j = if i = j then 0 else q.coeff {i, j} := by
  rfl

/-- The alternating matrix over `𝔽₂` vanishes on the diagonal. -/
theorem altMatrix_diag [DecidableEq ι] (q : BoolANF ι) (i : ι) :
    altMatrix q i i = 0 := by simp

/-- The alternating matrix over `𝔽₂` is symmetric. -/
theorem altMatrix_symm [DecidableEq ι] (q : BoolANF ι) : (altMatrix q)ᵀ = altMatrix q := by
  ext i j
  simp only [Matrix.transpose_apply, altMatrix_apply]
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := Ne.symm h
    simp [h, hji, Finset.pair_comm]

@[simp] theorem altMatrix_zero [DecidableEq ι] : altMatrix (0 : BoolANF ι) = 0 := by
  ext i j; simp

@[simp] theorem altMatrix_add [DecidableEq ι] (p q : BoolANF ι) :
    altMatrix (p + q) = altMatrix p + altMatrix q := by
  ext i j
  by_cases h : i = j <;> simp [h]

@[simp] theorem altMatrix_smul [DecidableEq ι] (c : ZMod 2) (q : BoolANF ι) :
    altMatrix (c • q) = c • altMatrix q := by
  ext i j
  by_cases h : i = j <;> simp [h]

@[simp] theorem altMatrix_quadPart [DecidableEq ι] (q : BoolANF ι) :
    altMatrix (quadPart q) = altMatrix q := by
  ext i j
  by_cases h : i = j
  · simp [h]
  · simp [h, homogPart_coeff, Finset.card_pair h]

/-- A homogeneous `2`-form vanishes iff its alternating matrix vanishes. -/
theorem altMatrix_eq_zero_iff [DecidableEq ι] {q : BoolANF ι} (hq : q ∈ homogSpace ι 2) :
    altMatrix q = 0 ↔ q = 0 := by
  constructor
  · intro h
    ext S
    by_cases h2 : S.card = 2
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
      have hij' := congr_fun (congr_fun h i) j
      simpa [altMatrix_apply, hij] using hij'
    · exact (mem_homogSpace_iff.mp hq) S h2
  · rintro rfl; exact altMatrix_zero

/-- Alternating matrix of a wedge of two linear forms `linForm u ∧ linForm v`. -/
theorem altMatrix_wedge_linForm [DecidableEq ι] (u v : ι → ZMod 2) (i j : ι) :
    altMatrix (wedge (linForm u) (linForm v)) i j = u i * v j + u j * v i := by
  by_cases h : i = j
  · subst h
    simp only [altMatrix_diag]
    exact (zmod2_add_self' (u i * v i)).symm
  · simp [altMatrix_apply, h, wedge_linForm_coeff u v h]

/-- Action of `altMatrix (linForm u ∧ linForm v)` on a vector `w`. -/
theorem altMatrix_wedge_linForm_mulVec [Fintype ι] [DecidableEq ι] (u v w : ι → ZMod 2) :
    altMatrix (wedge (linForm u) (linForm v)) *ᵥ w = (v ⬝ᵥ w) • u + (u ⬝ᵥ w) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, altMatrix_wedge_linForm, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Alternating rank of the quadratic part of `q`. -/
noncomputable def altRank [Fintype ι] [DecidableEq ι] (q : BoolANF ι) : ℕ :=
  (altMatrix q).rank

/-- Support subspace `Supp(q) ≤ ι → ZMod 2` of a two-form `q`, defined as the column space
(range) of its alternating matrix. -/
def altSupp [Fintype ι] [DecidableEq ι] (q : BoolANF ι) : Submodule (ZMod 2) (ι → ZMod 2) :=
  LinearMap.range (altMatrix q).mulVecLin

/-- Dimension of `altSupp q` equals `altRank q`. -/
theorem finrank_altSupp [Fintype ι] [DecidableEq ι] (q : BoolANF ι) :
    Module.finrank (ZMod 2) (altSupp q) = altRank q := by
  rfl

/-- Membership in `altSupp q` means lying in the column space of `altMatrix q`. -/
theorem mem_altSupp_iff [Fintype ι] [DecidableEq ι] {q : BoolANF ι} {w : ι → ZMod 2} :
    w ∈ altSupp q ↔ ∃ v : ι → ZMod 2, altMatrix q *ᵥ v = w := by
  rfl

/-- Subadditivity of alternating support. -/
theorem altSupp_add_le [Fintype ι] [DecidableEq ι] (p q : BoolANF ι) :
    altSupp (p + q) ≤ altSupp p ⊔ altSupp q := by
  rintro _ ⟨w, rfl⟩
  change (altMatrix (p + q)) *ᵥ w ∈ altSupp p ⊔ altSupp q
  rw [altMatrix_add, Matrix.add_mulVec]
  exact Submodule.add_mem_sup ⟨w, rfl⟩ ⟨w, rfl⟩

/-- Subadditivity of alternating rank. -/
theorem altRank_add_le [Fintype ι] [DecidableEq ι] (p q : BoolANF ι) :
    altRank (p + q) ≤ altRank p + altRank q := by
  rw [← finrank_altSupp, ← finrank_altSupp, ← finrank_altSupp]
  have hle : Module.finrank (ZMod 2) (altSupp (p + q)) ≤
      Module.finrank (ZMod 2) (altSupp p ⊔ altSupp q : Submodule (ZMod 2) (ι → ZMod 2)) :=
    Submodule.finrank_mono (altSupp_add_le p q)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (altSupp p) (altSupp q)
  omega

/-- Support of a decomposable `2`-form `linForm u ∧ linForm v` lies in `span{u, v}`. -/
theorem altSupp_wedge_linForm_le [Fintype ι] [DecidableEq ι] (u v : ι → ZMod 2) :
    altSupp (wedge (linForm u) (linForm v)) ≤ Submodule.span (ZMod 2) {u, v} := by
  rintro _ ⟨w, rfl⟩
  change altMatrix (wedge (linForm u) (linForm v)) *ᵥ w ∈ Submodule.span (ZMod 2) {u, v}
  rw [altMatrix_wedge_linForm_mulVec]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- Alternating rank of a decomposable `2`-form is at most `2`. -/
theorem altRank_wedge_linForm_le_two [Fintype ι] [DecidableEq ι] (u v : ι → ZMod 2) :
    altRank (wedge (linForm u) (linForm v)) ≤ 2 := by
  rw [← finrank_altSupp]
  calc Module.finrank (ZMod 2) (altSupp (wedge (linForm u) (linForm v)))
      ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({u, v} : Set (ι → ZMod 2))) :=
        Submodule.finrank_mono (altSupp_wedge_linForm_le u v)
    _ ≤ ({u, v} : Finset (ι → ZMod 2)).card := by
        simpa [Finset.coe_insert, Finset.coe_singleton] using
          finrank_span_le_card (R := ZMod 2) ({u, v} : Set (ι → ZMod 2))
    _ ≤ 2 := Finset.card_le_two

/-- A `2`-form is decomposable if it is a wedge of two linear forms. -/
def IsDecomposable [DecidableEq ι] (q : BoolANF ι) : Prop :=
  ∃ u v : ι → ZMod 2, q = wedge (linForm u) (linForm v)

/-- Characterization of `IsDecomposable` across module boundaries. -/
theorem isDecomposable_iff [DecidableEq ι] {q : BoolANF ι} :
    IsDecomposable q ↔ ∃ u v : ι → ZMod 2, q = wedge (linForm u) (linForm v) := by
  rfl

/-- Subspace `U ∧ L` of `2`-forms spanned by wedges `linForm u ∧ linForm v` with `u ∈ U`. -/
def wedgeWithSubspace [DecidableEq ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    Submodule (ZMod 2) (BoolANF ι) :=
  Submodule.span (ZMod 2) {q | ∃ u ∈ U, ∃ v : ι → ZMod 2, q = wedge (linForm u) (linForm v)}

/-- A wedge `linForm u ∧ linForm v` with `u ∈ U` belongs to `wedgeWithSubspace U`. -/
theorem wedge_mem_wedgeWithSubspace [DecidableEq ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {u : ι → ZMod 2} (hu : u ∈ U) (v : ι → ZMod 2) :
    wedge (linForm u) (linForm v) ∈ wedgeWithSubspace U :=
  Submodule.subset_span ⟨u, hu, v, rfl⟩

/-- Subspace `Λ² U` of `2`-forms spanned by wedges `linForm u₁ ∧ linForm u₂` with `u₁, u₂ ∈ U`. -/
def wedgeTwoSubspace [DecidableEq ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    Submodule (ZMod 2) (BoolANF ι) :=
  Submodule.span (ZMod 2) {q | ∃ u ∈ U, ∃ v ∈ U, q = wedge (linForm u) (linForm v)}

/-- A wedge `linForm u ∧ linForm v` with `u, v ∈ U` belongs to `wedgeTwoSubspace U`. -/
theorem wedge_mem_wedgeTwoSubspace [DecidableEq ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {u v : ι → ZMod 2} (hu : u ∈ U) (hv : v ∈ U) :
    wedge (linForm u) (linForm v) ∈ wedgeTwoSubspace U :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

/-- `Λ² U` is contained in `U ∧ L`. -/
theorem wedgeTwoSubspace_le_wedgeWithSubspace [DecidableEq ι]
    (U : Submodule (ZMod 2) (ι → ZMod 2)) :
    wedgeTwoSubspace U ≤ wedgeWithSubspace U := by
  refine Submodule.span_mono ?_
  rintro q ⟨u, hu, v, _, rfl⟩
  exact ⟨u, hu, v, rfl⟩

/-- Every element of `Λ² U` has alternating support contained in `U`. -/
theorem altSupp_le_of_mem_wedgeTwoSubspace [Fintype ι] [DecidableEq ι]
    {U : Submodule (ZMod 2) (ι → ZMod 2)} {q : BoolANF ι} (hq : q ∈ wedgeTwoSubspace U) :
    altSupp q ≤ U := by
  refine Submodule.span_induction (p := fun x _ ↦ altSupp x ≤ U) ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    refine (altSupp_wedge_linForm_le u v).trans ?_
    rw [Submodule.span_le]
    rintro x (rfl | rfl) <;> assumption
  · simp [altSupp]
  · intro x y _ _ hx hy
    exact (altSupp_add_le x y).trans (sup_le hx hy)
  · intro c x _ hx
    rintro _ ⟨w, rfl⟩
    change altMatrix (c • x) *ᵥ w ∈ U
    rw [altMatrix_smul, Matrix.smul_mulVec]
    exact U.smul_mem c (hx ⟨w, rfl⟩)

/-- Every element of `U ∧ L` with `U = span{u₁, u₂}` has the form `u₁ ∧ x + u₂ ∧ y`. -/
theorem exists_wedgeWithSubspace_eq_two [DecidableEq ι] {u₁ u₂ : ι → ZMod 2}
    {ω : BoolANF ι} (hω : ω ∈ wedgeWithSubspace (Submodule.span (ZMod 2) {u₁, u₂})) :
    ∃ x y : ι → ZMod 2, ω = wedge (linForm u₁) (linForm x) + wedge (linForm u₂) (linForm y) := by
  refine Submodule.span_induction
    (p := fun q _ ↦ ∃ x y : ι → ZMod 2,
      q = wedge (linForm u₁) (linForm x) + wedge (linForm u₂) (linForm y))
    ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨u, hu, v, rfl⟩
    rw [Submodule.mem_span_pair] at hu
    obtain ⟨a, b, rfl⟩ := hu
    refine ⟨a • v, b • v, ?_⟩
    simp only [linForm_add, linForm_smul, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply]
  · exact ⟨0, 0, by simp⟩
  · rintro _ _ _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
    refine ⟨x₁ + x₂, y₁ + y₂, ?_⟩
    simp only [linForm_add, map_add]
    abel
  · rintro c _ _ ⟨x, y, rfl⟩
    refine ⟨c • x, c • y, ?_⟩
    simp only [linForm_smul, map_smul, smul_add]

/-- Rank-four support inclusion:
if `ω` has alternating rank `4`, `U ≤ L` has dimension `2`, and `ω ∈ U ∧ L`, then
`U ≤ altSupp ω`. -/
theorem rank_four_support [Fintype ι] [DecidableEq ι] {ω : BoolANF ι}
    {U : Submodule (ZMod 2) (ι → ZMod 2)}
    (hrank : altRank ω = 4) (hU : Module.finrank (ZMod 2) U = 2)
    (hmem : ω ∈ wedgeWithSubspace U) : U ≤ altSupp ω := by
  have hbasis := Module.finBasisOfFinrankEq (ZMod 2) U hU
  let u₁ : ι → ZMod 2 := (hbasis 0 : ι → ZMod 2)
  let u₂ : ι → ZMod 2 := (hbasis 1 : ι → ZMod 2)
  have hUeq : U = Submodule.span (ZMod 2) {u₁, u₂} := by
    apply le_antisymm
    · intro x hx
      have hrepr := hbasis.sum_repr ⟨x, hx⟩
      have hval := congr_arg Subtype.val hrepr
      simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower] at hval
      rw [← hval]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact (hbasis 0).2
      · exact (hbasis 1).2
  rw [hUeq] at hmem ⊢
  obtain ⟨x, y, rfl⟩ := exists_wedgeWithSubspace_eq_two hmem
  let W : Submodule (ZMod 2) (ι → ZMod 2) := Submodule.span (ZMod 2) {u₁, u₂, x, y}
  have hsupp_le :
      altSupp (wedge (linForm u₁) (linForm x) + wedge (linForm u₂) (linForm y)) ≤ W := by
    refine (altSupp_add_le _ _).trans (sup_le ?_ ?_)
    · refine (altSupp_wedge_linForm_le u₁ x).trans (Submodule.span_mono ?_)
      rintro z (rfl | rfl) <;> simp
    · refine (altSupp_wedge_linForm_le u₂ y).trans (Submodule.span_mono ?_)
      rintro z (rfl | rfl) <;> simp
  have hWdim : Module.finrank (ZMod 2) W ≤ 4 := by
    calc Module.finrank (ZMod 2) W
        ≤ ({u₁, u₂, x, y} : Finset (ι → ZMod 2)).card := by
          simpa [W, Finset.coe_insert, Finset.coe_singleton] using
            finrank_span_le_card (R := ZMod 2) ({u₁, u₂, x, y} : Set (ι → ZMod 2))
      _ ≤ 4 := by
          calc ({u₁, u₂, x, y} : Finset (ι → ZMod 2)).card
              ≤ ({u₂, x, y} : Finset (ι → ZMod 2)).card + 1 := Finset.card_insert_le _ _
            _ ≤ (({x, y} : Finset (ι → ZMod 2)).card + 1) + 1 := by
                gcongr; exact Finset.card_insert_le _ _
            _ ≤ (2 + 1) + 1 := by gcongr; exact Finset.card_le_two
            _ = 4 := rfl
  have hEq : altSupp (wedge (linForm u₁) (linForm x) + wedge (linForm u₂) (linForm y)) = W :=
    Submodule.eq_of_le_of_finrank_le hsupp_le (by rw [finrank_altSupp, hrank]; exact hWdim)
  rw [hEq]
  refine Submodule.span_mono ?_
  rintro z (rfl | rfl) <;> simp

/-- If a nonzero linear form `linForm v` annihilates a `2`-form `q` under `wedge`, then `q`
factors as `linForm v ∧ linForm w` for an explicit `w`. -/
theorem exists_eq_wedge_of_wedge_linForm_eq_zero [DecidableEq ι] {v : ι → ZMod 2}
    {q : BoolANF ι} (hq : q ∈ homogSpace ι 2) (hv : v ≠ 0)
    (hwedge : wedge (linForm v) q = 0) :
    ∃ w : ι → ZMod 2, q = wedge (linForm v) (linForm w) := by
  have hex : ∃ i₀ : ι, v i₀ ≠ 0 := Function.ne_iff.mp hv
  obtain ⟨i₀, hi₀⟩ := hex
  have hvi₀ : v i₀ = 1 := zmod2_eq_one_of_ne_zero' hi₀
  refine ⟨fun j ↦ altMatrix q i₀ j, ?_⟩
  ext S
  by_cases h2 : S.card = 2
  · obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.mp h2
    rw [wedge_linForm_coeff v _ hjk]
    by_cases hj : j = i₀
    · subst hj
      simp [hvi₀, altMatrix_apply, hjk]
    · by_cases hk : k = i₀
      · subst hk
        simp [hvi₀, altMatrix_apply, hjk.symm, Finset.pair_comm]
      · have h3 := congr_arg (fun f : BoolANF ι ↦ f.coeff {i₀, j, k}) hwedge
        rw [wedge_linForm_quad_coeff v (Ne.symm hj) (Ne.symm hk) hjk, zero_coeff, hvi₀,
          one_mul] at h3
        simp only [altMatrix_apply, Ne.symm hj, Ne.symm hk, ↓reduceIte]
        have hadd : q.coeff {j, k} + (v j * q.coeff {i₀, k} + v k * q.coeff {i₀, j}) = 0 := by
          simpa [add_assoc] using h3
        exact zmod2_eq_of_add_eq_zero hadd
  · rw [(mem_homogSpace_iff.mp hq) S h2]
    exact ((mem_homogSpace_iff.mp
      (wedge_mem_homogSpace (linForm_mem_linSpace v) (linForm_mem_linSpace _))) S h2).symm

/-- Wedging by a `2`-form of alternating rank at least `4` is injective on linear forms. -/
theorem eq_zero_of_wedge_linForm_eq_zero_of_four_le_altRank [Fintype ι] [DecidableEq ι]
    {q : BoolANF ι} (hq : q ∈ homogSpace ι 2) (hrank : 4 ≤ altRank q)
    {v : ι → ZMod 2} (hwedge : wedge (linForm v) q = 0) : v = 0 := by
  by_contra hv
  obtain ⟨w, rfl⟩ := exists_eq_wedge_of_wedge_linForm_eq_zero hq hv hwedge
  have hle := altRank_wedge_linForm_le_two v w
  omega

/-- A linear form annihilates a nonzero decomposable `2`-form `linForm a ∧ linForm b` iff it lies
in `span{a, b}`. -/
theorem wedge_linForm_wedge_eq_zero_iff [Finite ι] [DecidableEq ι] {a b v : ι → ZMod 2}
    (hab : wedge (linForm a) (linForm b) ≠ 0) :
    wedge (linForm v) (wedge (linForm a) (linForm b)) = 0 ↔
      v ∈ Submodule.span (ZMod 2) {a, b} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro h
    by_cases hv : v = 0
    · subst hv; exact Submodule.zero_mem _
    · obtain ⟨w, heq⟩ := exists_eq_wedge_of_wedge_linForm_eq_zero
        (wedge_mem_homogSpace (linForm_mem_linSpace a) (linForm_mem_linSpace b)) hv h
      have hne : wedge (linForm v) (linForm w) ≠ 0 := heq ▸ hab
      have hsupp : altSupp (wedge (linForm v) (linForm w)) ≤ Submodule.span (ZMod 2) {a, b} := by
        rw [← heq]
        exact altSupp_wedge_linForm_le a b
      have hv_mem : v ∈ altSupp (wedge (linForm v) (linForm w)) := by
        have hmat : altMatrix (wedge (linForm v) (linForm w)) ≠ 0 := by
          intro hm
          exact hne ((altMatrix_eq_zero_iff
            (wedge_mem_homogSpace (linForm_mem_linSpace v) (linForm_mem_linSpace w))).mp hm)
        have hex : ∃ i j : ι, altMatrix (wedge (linForm v) (linForm w)) i j ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hmat
          ext i j
          exact hall i j
        obtain ⟨i, j, hij⟩ := hex
        rw [altMatrix_wedge_linForm] at hij
        have h1 : v i * w j + v j * w i = 1 := zmod2_eq_one_of_ne_zero' hij
        let u : ι → ZMod 2 := Pi.single j (v i) + Pi.single i (v j)
        refine ⟨u, ?_⟩
        change altMatrix (wedge (linForm v) (linForm w)) *ᵥ u = v
        rw [altMatrix_wedge_linForm_mulVec]
        have hvu : v ⬝ᵥ u = 0 := by
          simp only [u, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib,
            Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [mul_comm (v j) (v i)]
          exact zmod2_add_self' _
        have hwu : w ⬝ᵥ u = 1 := by
          simp only [u, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib,
            Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [mul_comm (w j) (v i), mul_comm (w i) (v j)]
          exact h1
        rw [hwu, hvu, one_smul, zero_smul, add_zero]
      exact hsupp hv_mem
  · intro hv
    rw [Submodule.mem_span_pair] at hv
    obtain ⟨c₁, c₂, rfl⟩ := hv
    simp only [linForm_add, linForm_smul, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply]
    have h1 : wedge (linForm a) (wedge (linForm a) (linForm b)) = 0 := by
      rw [← wedge_assoc, wedge_self_eq_zero (linForm_coeff_of_card_ne_one a (by simp)),
        map_zero, LinearMap.zero_apply]
    have h2 : wedge (linForm b) (wedge (linForm a) (linForm b)) = 0 := by
      rw [wedge_comm (linForm a) (linForm b), ← wedge_assoc,
        wedge_self_eq_zero (linForm_coeff_of_card_ne_one b (by simp)),
        map_zero, LinearMap.zero_apply]
    simp [h1, h2]

end AlternatingMatrix

end BoolANF

end CslibFrontier.Computability.Circuit.Boolean.Zhegalkin
