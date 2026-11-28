module

public import Mathlib.Data.Finset.Card
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal

import Mathlib.Data.Finsupp.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Macaulay Bases, Extension Degree, and Cartesian Product Subadditivity

This module defines vanishing ideals, Macaulay bases (H-bases / Gröbner generating sets), Macaulay
complexity, and extension degree of subsets of affine space, and proves finite-set interpolation
over fields together with subadditivity under Cartesian products. All results are proved under
standard Lean axioms.

## Main definitions

* `CslibFrontier.MvPolynomial.vanishingIdeal`: the ideal of multivariate polynomials vanishing on a
  subset `V ⊆ (σ → R)`.
* `CslibFrontier.MvPolynomial.IsMacaulayBasis`: a finite subset `G ⊆ I` such that every `P ∈ I`
  admits a degree-bounded representation `P = ∑ g ∈ G, h_g * g` with
  `(h_g * g).totalDegree ≤ P.totalDegree`.
* `CslibFrontier.MvPolynomial.macaulayComplexity`: the minimum cardinality of a Macaulay basis of
  the vanishing ideal of `V`.
* `CslibFrontier.MvPolynomial.ExtendsOn`, `CslibFrontier.MvPolynomial.HasExtensionDegreeLE`,
  `CslibFrontier.MvPolynomial.extensionDegree`: low-degree polynomial extension of functions on `V`.
* `CslibFrontier.MvPolynomial.prodSet`: Cartesian product `V₁ × V₂ ⊆ (σ₁ ⊕ σ₂ → R)`.

## Main results

* `CslibFrontier.MvPolynomial.hasExtensionDegreeLE_of_finite`: over a field, every finite set `V`
  has extension degree at most `|V| - 1`.
* `CslibFrontier.MvPolynomial.IsMacaulayBasis.prod`: the embedded union of Macaulay bases of
  `vanishingIdeal V₁` and `vanishingIdeal V₂` is a Macaulay basis of
  `vanishingIdeal (prodSet V₁ V₂)`.
* `CslibFrontier.MvPolynomial.HasExtensionDegreeLE.prod`,
  `CslibFrontier.MvPolynomial.extensionDegree_prod_le`: subadditivity of extension degree under
  Cartesian products.

-/

public section

open MvPolynomial Finset
open scoped BigOperators

namespace CslibFrontier.MvPolynomial

/-! ### Vanishing ideals, Macaulay bases, and extension degree -/

section BasicDefs

variable {σ R : Type*} [CommRing R]

/-- The ideal of multivariate polynomials in `MvPolynomial σ R` vanishing at every point of `V`. -/
def vanishingIdeal (V : Set (σ → R)) : Ideal (MvPolynomial σ R) where
  carrier := {P | ∀ x ∈ V, eval x P = 0}
  add_mem' {P Q} hP hQ x hx := by simp [hP x hx, hQ x hx]
  zero_mem' x _ := by simp
  smul_mem' c {P} hP x hx := by simp [smul_eq_mul, hP x hx]

theorem mem_vanishingIdeal_iff {V : Set (σ → R)} {P : MvPolynomial σ R} :
    P ∈ vanishingIdeal V ↔ ∀ x ∈ V, eval x P = 0 :=
  Iff.rfl

theorem vanishingIdeal_antitone : Antitone (vanishingIdeal (σ := σ) (R := R)) :=
  fun _ _ hsub _ hP x hx => hP x (hsub hx)

@[simp]
theorem vanishingIdeal_empty : vanishingIdeal (∅ : Set (σ → R)) = ⊤ := by
  ext P
  simp [mem_vanishingIdeal_iff]

/-- A finite set `G ⊆ I` is a *Macaulay basis* (also known as an H-basis or Gröbner generating set)
of the ideal `I` if every polynomial `P ∈ I` can be written as a linear combination
`P = ∑ g ∈ h.support, h g * g` supported on `G` with `(h g * g).totalDegree ≤ P.totalDegree` for
every term. -/
def IsMacaulayBasis (G : Set (MvPolynomial σ R)) (I : Ideal (MvPolynomial σ R)) : Prop :=
  G.Finite ∧ G ⊆ I ∧
    ∀ P ∈ I, ∃ h : MvPolynomial σ R →₀ MvPolynomial σ R,
      (h.support : Set (MvPolynomial σ R)) ⊆ G ∧
      P = ∑ g ∈ h.support, h g * g ∧
      ∀ g ∈ h.support, (h g * g).totalDegree ≤ P.totalDegree

theorem isMacaulayBasis_iff {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)} :
    IsMacaulayBasis G I ↔
      G.Finite ∧ G ⊆ I ∧
        ∀ P ∈ I, ∃ h : MvPolynomial σ R →₀ MvPolynomial σ R,
          (h.support : Set (MvPolynomial σ R)) ⊆ G ∧
          P = ∑ g ∈ h.support, h g * g ∧
          ∀ g ∈ h.support, (h g * g).totalDegree ≤ P.totalDegree :=
  Iff.rfl

/-- Equivalent characterization of `IsMacaulayBasis` for a `Finset` of generators using total
functions on `G`. -/
theorem isMacaulayBasis_coe_iff {G : Finset (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)} :
    IsMacaulayBasis (G : Set (MvPolynomial σ R)) I ↔
      (G : Set (MvPolynomial σ R)) ⊆ I ∧
        ∀ P ∈ I, ∃ h : MvPolynomial σ R → MvPolynomial σ R,
          P = ∑ g ∈ G, h g * g ∧ ∀ g ∈ G, (h g * g).totalDegree ≤ P.totalDegree := by
  classical
  constructor
  · rintro ⟨_, hGI, hrep⟩
    refine ⟨hGI, fun P hP => ?_⟩
    obtain ⟨h, hsupp, hsum, hdeg⟩ := hrep P hP
    refine ⟨fun g => h g, ?_, fun g _ => ?_⟩
    · rw [hsum]
      refine Finset.sum_subset (fun g hg => Finset.mem_coe.mp (hsupp hg)) ?_
      intro g _ hgn
      simp [Finsupp.notMem_support_iff.mp hgn]
    · by_cases hg : g ∈ h.support
      · exact hdeg g hg
      · simp [Finsupp.notMem_support_iff.mp hg]
  · rintro ⟨hGI, hrep⟩
    refine ⟨G.finite_toSet, hGI, fun P hP => ?_⟩
    obtain ⟨h, hsum, hdeg⟩ := hrep P hP
    let hf : MvPolynomial σ R →₀ MvPolynomial σ R :=
      Finsupp.onFinset G (fun g => if g ∈ G then h g else 0) (fun g hg => by
        by_contra hgn
        simp [hgn] at hg)
    have hsupp : (hf.support : Set (MvPolynomial σ R)) ⊆ (G : Set (MvPolynomial σ R)) := by
      intro g hg
      have := Finsupp.support_onFinset_subset (s := G)
        (f := fun g => if g ∈ G then h g else 0) (hf := fun g hg => by
          by_contra hgn; simp [hgn] at hg) hg
      exact Finset.mem_coe.mpr this
    refine ⟨hf, hsupp, ?_, ?_⟩
    · rw [hsum]
      symm
      refine Finset.sum_subset_zero_on_sdiff
        (fun g hg => Finset.mem_coe.mp (hsupp hg)) ?_ ?_
      · intro g hg
        have hgn : g ∉ hf.support := (Finset.mem_sdiff.mp hg).2
        have hgG : g ∈ G := (Finset.mem_sdiff.mp hg).1
        have : h g = 0 := by
          have := Finsupp.notMem_support_iff.mp hgn
          simpa [hf, hgG] using this
        simp [this]
      · intro g hg
        have hgG : g ∈ G := Finset.mem_coe.mp (hsupp hg)
        simp [hf, hgG]
    · intro g hg
      have hgG : g ∈ G := Finset.mem_coe.mp (hsupp hg)
      simpa [hf, hgG] using hdeg g hgG

theorem IsMacaulayBasis.finite {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (h : IsMacaulayBasis G I) : G.Finite := h.1

theorem IsMacaulayBasis.subset {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (h : IsMacaulayBasis G I) : G ⊆ I := h.2.1

theorem IsMacaulayBasis.mono {G G' : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (h : IsMacaulayBasis G I) (hfin : G'.Finite) (hGG' : G ⊆ G') (hG'I : G' ⊆ I) :
    IsMacaulayBasis G' I := by
  refine ⟨hfin, hG'I, fun P hP => ?_⟩
  obtain ⟨f, hsupp, hsum, hdeg⟩ := h.2.2 P hP
  exact ⟨f, hsupp.trans hGG', hsum, hdeg⟩

theorem IsMacaulayBasis.ideal_eq_span {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (h : IsMacaulayBasis G I) : I = Ideal.span G := by
  apply le_antisymm
  · intro P hP
    obtain ⟨f, hsupp, hsum, _⟩ := h.2.2 P hP
    rw [hsum]
    exact Ideal.sum_mem _ fun g hg =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span (hsupp hg))
  · exact Ideal.span_le.mpr h.2.1

/-- The *Macaulay complexity* (or Gröbner complexity) of `V ⊆ (σ → R)` is the smallest cardinality
of a finite Macaulay basis of `vanishingIdeal V`. -/
noncomputable def macaulayComplexity (V : Set (σ → R)) : ℕ :=
  sInf {k : ℕ | ∃ G : Finset (MvPolynomial σ R),
    G.card = k ∧ IsMacaulayBasis (G : Set (MvPolynomial σ R)) (vanishingIdeal V)}

theorem le_macaulayComplexity {V : Set (σ → R)} {n : ℕ}
    (hex : ∃ G : Finset (MvPolynomial σ R),
      IsMacaulayBasis (G : Set (MvPolynomial σ R)) (vanishingIdeal V))
    (hle : ∀ G : Finset (MvPolynomial σ R),
      IsMacaulayBasis (G : Set (MvPolynomial σ R)) (vanishingIdeal V) → n ≤ G.card) :
    n ≤ macaulayComplexity V := by
  obtain ⟨G, hG⟩ := hex
  exact le_csInf ⟨G.card, G, rfl, hG⟩ (by rintro _ ⟨G', rfl, hG'⟩; exact hle G' hG')

theorem macaulayComplexity_le_card {V : Set (σ → R)} {G : Finset (MvPolynomial σ R)}
    (hG : IsMacaulayBasis (G : Set (MvPolynomial σ R)) (vanishingIdeal V)) :
    macaulayComplexity V ≤ G.card :=
  Nat.sInf_le ⟨G, rfl, hG⟩

theorem exists_macaulayBasis_card_eq {V : Set (σ → R)}
    (hex : ∃ G : Finset (MvPolynomial σ R),
      IsMacaulayBasis (G : Set (MvPolynomial σ R)) (vanishingIdeal V)) :
    ∃ G : Finset (MvPolynomial σ R),
      G.card = macaulayComplexity V ∧
      IsMacaulayBasis (G : Set (MvPolynomial σ R)) (vanishingIdeal V) := by
  obtain ⟨G₀, hG₀⟩ := hex
  exact Nat.sInf_mem (s := {k : ℕ | ∃ G : Finset (MvPolynomial σ R),
    G.card = k ∧ IsMacaulayBasis (G : Set (MvPolynomial σ R)) (vanishingIdeal V)})
    ⟨G₀.card, G₀, rfl, hG₀⟩

/-- A polynomial `P` extends a function `f : V → R` if `eval x P = f ⟨x, hx⟩` for all `x ∈ V`. -/
def ExtendsOn (V : Set (σ → R)) (f : V → R) (P : MvPolynomial σ R) : Prop :=
  ∀ v : V, eval v.1 P = f v

/-- Every function `V → R` can be extended to a polynomial of total degree at most `d`. -/
def HasExtensionDegreeLE (V : Set (σ → R)) (d : ℕ) : Prop :=
  ∀ f : V → R, ∃ P : MvPolynomial σ R, P.totalDegree ≤ d ∧ ExtendsOn V f P

theorem HasExtensionDegreeLE.exists_poly {V : Set (σ → R)} {d : ℕ}
    (h : HasExtensionDegreeLE V d) (f : V → R) :
    ∃ P : MvPolynomial σ R, P.totalDegree ≤ d ∧ ∀ v : V, eval v.1 P = f v :=
  h f

theorem hasExtensionDegreeLE_iff {V : Set (σ → R)} {d : ℕ} :
    HasExtensionDegreeLE V d ↔
      ∀ f : V → R, ∃ P : MvPolynomial σ R, P.totalDegree ≤ d ∧ ∀ v : V, eval v.1 P = f v :=
  Iff.rfl

/-- The *extension degree* of `V ⊆ (σ → R)` is the smallest `d : ℕ` such that every function
`V → R` extends to a polynomial of total degree at most `d`. -/
noncomputable def extensionDegree (V : Set (σ → R)) : ℕ :=
  sInf {d : ℕ | HasExtensionDegreeLE V d}

theorem hasExtensionDegreeLE_mono {V : Set (σ → R)} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : HasExtensionDegreeLE V d₁) : HasExtensionDegreeLE V d₂ :=
  fun f => let ⟨P, hdeg, hext⟩ := h f; ⟨P, hdeg.trans hd, hext⟩

theorem extensionDegree_le {V : Set (σ → R)} {d : ℕ} (h : HasExtensionDegreeLE V d) :
    extensionDegree V ≤ d :=
  Nat.sInf_le h

theorem hasExtensionDegreeLE_extensionDegree {V : Set (σ → R)}
    (hex : ∃ d, HasExtensionDegreeLE V d) :
    HasExtensionDegreeLE V (extensionDegree V) :=
  Nat.sInf_mem (s := {d : ℕ | HasExtensionDegreeLE V d}) hex

theorem le_extensionDegree {V : Set (σ → R)} {d : ℕ}
    (h : ∀ d' < d, ¬ HasExtensionDegreeLE V d') (hex : ∃ d₀, HasExtensionDegreeLE V d₀) :
    d ≤ extensionDegree V := by
  by_contra hlt
  push Not at hlt
  exact h (extensionDegree V) hlt (hasExtensionDegreeLE_extensionDegree hex)

/-- Cartesian product of subsets `V₁ ⊆ (σ₁ → R)` and `V₂ ⊆ (σ₂ → R)` inside `(σ₁ ⊕ σ₂ → R)`. -/
def prodSet {σ₁ σ₂ : Type*} (V₁ : Set (σ₁ → R)) (V₂ : Set (σ₂ → R)) : Set (σ₁ ⊕ σ₂ → R) :=
  {x | (x ∘ Sum.inl) ∈ V₁ ∧ (x ∘ Sum.inr) ∈ V₂}

omit [CommRing R] in
theorem mem_prodSet_iff {σ₁ σ₂ : Type*} {V₁ : Set (σ₁ → R)} {V₂ : Set (σ₂ → R)}
    {x : σ₁ ⊕ σ₂ → R} :
    x ∈ prodSet V₁ V₂ ↔ (x ∘ Sum.inl) ∈ V₁ ∧ (x ∘ Sum.inr) ∈ V₂ :=
  Iff.rfl

omit [CommRing R] in
theorem prodSet_finite {σ₁ σ₂ : Type*} {V₁ : Set (σ₁ → R)} {V₂ : Set (σ₂ → R)}
    (h₁ : V₁.Finite) (h₂ : V₂.Finite) : (prodSet V₁ V₂).Finite := by
  have hsub : prodSet V₁ V₂ ⊆
      (fun p : (σ₁ → R) × (σ₂ → R) => Sum.elim p.1 p.2) '' (V₁ ×ˢ V₂) := by
    intro x hx
    refine ⟨(x ∘ Sum.inl, x ∘ Sum.inr), ⟨hx.1, hx.2⟩, ?_⟩
    funext s
    cases s <;> rfl
  exact ((h₁.prod h₂).image _).subset hsub

end BasicDefs

/-! ### Finite-set interpolation over fields -/

private theorem finsupp_sum_apply {α β ι : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private theorem mem_support_finset_sum {α β ι : Type*} [AddCommMonoid β]
    {s : Finset ι} {f : ι → α →₀ β} {x : α} (hx : x ∈ (s.sum f).support) :
    ∃ i ∈ s, x ∈ (f i).support := by
  classical
  by_contra h
  push Not at h
  have hzero : (s.sum f) x = 0 := by
    rw [finsupp_sum_apply]
    exact Finset.sum_eq_zero fun i hi => Finsupp.notMem_support_iff.mp (h i hi)
  exact Finsupp.mem_support_iff.mp hx hzero

private theorem mapDomain_apply_of_inj {α β M : Type*} [AddCommMonoid M]
    {f : α → β} (hf : Function.Injective f) (a : α →₀ M) (x : α) :
    Finsupp.mapDomain f a (f x) = a x := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  by_cases hx : x ∈ a.support
  · rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; exact Finsupp.single_eq_of_ne (fun h => hy (hf h.symm))
    · intro h; exact (h hx).elim
  · rw [Finsupp.notMem_support_iff.mp hx]
    exact Finset.sum_eq_zero fun y hy =>
      Finsupp.single_eq_of_ne (fun h => hx (hf h.symm ▸ hy))

private theorem mapDomain_apply_of_notMem_range {α β M : Type*} [AddCommMonoid M]
    {f : α → β} (a : α →₀ M) {y : β} (hy : y ∉ Set.range f) :
    Finsupp.mapDomain f a y = 0 := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun x _ => Finsupp.single_eq_of_ne (fun h => hy ⟨x, h.symm⟩)

private theorem degree_mapDomain_eq {α β : Type*} (f : α → β) (e : α →₀ ℕ) :
    (Finsupp.mapDomain f e).degree = e.degree := by
  change (Finsupp.mapDomain f e).sum (fun _ n => n) = e.sum (fun _ n => n)
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

section FieldInterpolation

variable {σ K : Type*} [Field K]

/-- Over a field, every finite subset `V ⊆ (σ → K)` admits indicator polynomials of degree at most
`|V| - 1`, hence has finite extension degree at most `|V| - 1`. -/
theorem hasExtensionDegreeLE_of_finite {V : Set (σ → K)} (hV : V.Finite) :
    HasExtensionDegreeLE V (hV.toFinset.card - 1) := by
  classical
  let s := hV.toFinset
  have hind : ∀ v ∈ s, ∃ P : MvPolynomial σ K,
      P.totalDegree ≤ s.card - 1 ∧ eval v P = 1 ∧ ∀ w ∈ s, w ≠ v → eval w P = 0 := by
    intro v hv
    have hdiff : ∀ w : {w // w ∈ s.erase v}, ∃ i : σ, v i ≠ w.1 i := by
      intro w
      have hne : v ≠ w.1 := (Finset.mem_erase.mp w.2).1.symm
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    choose coord hcoord using hdiff
    let fac : {w // w ∈ s.erase v} → MvPolynomial σ K := fun w =>
      C (v (coord w) - w.1 (coord w))⁻¹ * (X (coord w) - C (w.1 (coord w)))
    refine ⟨∏ w : {w // w ∈ s.erase v}, fac w, ?_, ?_, ?_⟩
    · have hfac_deg : ∀ w : {w // w ∈ s.erase v}, (fac w).totalDegree ≤ 1 := by
        intro w
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        exact (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
      calc (∏ w : {w // w ∈ s.erase v}, fac w).totalDegree
          ≤ ∑ w : {w // w ∈ s.erase v}, (fac w).totalDegree := totalDegree_finsetProd _ _
        _ ≤ ∑ _w : {w // w ∈ s.erase v}, 1 := Finset.sum_le_sum fun w _ => hfac_deg w
        _ = (s.erase v).card := by simp
        _ = s.card - 1 := Finset.card_erase_of_mem hv
    · rw [map_prod]
      refine Finset.prod_eq_one fun w _ => ?_
      have hne : v (coord w) - w.1 (coord w) ≠ 0 := sub_ne_zero.mpr (hcoord w)
      simp [fac, inv_mul_cancel₀ hne]
    · intro w hw hne
      rw [map_prod]
      refine Finset.prod_eq_zero (i := ⟨w, Finset.mem_erase.mpr ⟨hne, hw⟩⟩) (Finset.mem_univ _) ?_
      simp [fac]
  choose ind hind_deg hind_one hind_zero using hind
  intro f
  refine ⟨∑ v ∈ s.attach, C (f ⟨v.1, hV.mem_toFinset.mp v.2⟩) * ind v.1 v.2, ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro v _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hind_deg v.1 v.2
  · intro u
    have hu : u.1 ∈ s := hV.mem_toFinset.mpr u.2
    rw [map_sum, Finset.sum_eq_single ⟨u.1, hu⟩]
    · simp [hind_one u.1 hu]
    · intro v _ hvu
      have hne : u.1 ≠ v.1 := fun h => hvu (Subtype.ext h.symm)
      simp [hind_zero v.1 v.2 u.1 hu hne]
    · intro h
      exact (h (Finset.mem_attach _ _)).elim

theorem exists_hasExtensionDegreeLE_of_finite {V : Set (σ → K)} (hV : V.Finite) :
    ∃ d, HasExtensionDegreeLE V d :=
  ⟨hV.toFinset.card - 1, hasExtensionDegreeLE_of_finite hV⟩

theorem totalDegree_monomial_le_of_mem_support {P : MvPolynomial σ K} {e : σ →₀ ℕ}
    (he : e ∈ P.support) : e.degree ≤ P.totalDegree := by
  rw [totalDegree]
  exact Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ n => n) he

/-- Helper: total degree of a monomial `monomial e c` is at most `e.degree`. -/
theorem totalDegree_monomial_le {R' : Type*} [CommSemiring R'] (e : σ →₀ ℕ) (c : R') :
    (monomial e c).totalDegree ≤ e.degree := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · rw [totalDegree_monomial _ hc]
    exact le_rfl

/-- Evaluation map from polynomials to functions on `V`. -/
private noncomputable def evalOnLinearMap (V : Set (σ → K)) : MvPolynomial σ K →ₗ[K] (V → K) where
  toFun P v := eval v.1 P
  map_add' P Q := funext fun v => map_add (eval v.1) P Q
  map_smul' c P := funext fun v => by simp [smul_eq_mul]

/-- The image of polynomials of total degree at most `i` in `V → K`. -/
private noncomputable def evalSubmoduleLE (V : Set (σ → K)) (i : ℕ) : Submodule K (V → K) :=
  (restrictTotalDegree σ K i).map (evalOnLinearMap V)

private theorem evalSubmoduleLE_mono (V : Set (σ → K)) : Monotone (evalSubmoduleLE V) :=
  fun _ _ h => Submodule.map_mono fun P hP =>
    (mem_restrictTotalDegree σ _ P).mpr (((mem_restrictTotalDegree σ _ P).mp hP).trans h)

/-- Existence of a degree-respecting monomial basis `M` for functions on a finite set `V`:
the evaluations of `{monomial e 1 | e ∈ M}` are linearly independent and span `V → K`, and for
every `i`, the subset `{e ∈ M | e.degree ≤ i}` already spans `evalSubmoduleLE V i`. -/
private theorem exists_degreeRespecting_monomial_basis {V : Set (σ → K)} (hV : V.Finite) :
    ∃ M : Finset (σ →₀ ℕ),
      LinearIndependent K (fun e : M => (evalOnLinearMap V (monomial e.1 1) : V → K)) ∧
      (∀ i, evalSubmoduleLE V i ≤
        Submodule.span K ((fun e : σ →₀ ℕ => evalOnLinearMap V (monomial e 1)) ''
          {e ∈ (M : Set (σ →₀ ℕ)) | e.degree ≤ i})) ∧
      (∀ f : V → K, ∃ c : M → K,
        f = ∑ e : M, c e • evalOnLinearMap V (monomial e.1 1)) := by
  classical
  let d := extensionDegree V
  have hd : HasExtensionDegreeLE V d :=
    hasExtensionDegreeLE_extensionDegree (exists_hasExtensionDegreeLE_of_finite hV)
  -- Helper: any subset of `s` linearly independent in `W` extends to a subset spanning `W`
  -- within a given spanning set `S`.
  have hstep : ∀ (i : ℕ) (Mprev : Finset (σ →₀ ℕ)),
      (∀ e ∈ Mprev, e.degree ≤ i) →
      LinearIndependent K (fun e : Mprev => evalOnLinearMap V (monomial e.1 1)) →
      ∃ Mnext : Finset (σ →₀ ℕ),
        Mprev ⊆ Mnext ∧
        (∀ e ∈ Mnext, e.degree ≤ i + 1) ∧
        LinearIndependent K (fun e : Mnext => evalOnLinearMap V (monomial e.1 1)) ∧
        evalSubmoduleLE V (i + 1) ≤
          Submodule.span K ((fun e => evalOnLinearMap V (monomial e 1)) ''
            (Mnext : Set (σ →₀ ℕ))) := by
    intro i Mprev hdeg hli
    have : Finite V := hV.to_subtype
    have : FiniteDimensional K (V → K) := Module.Finite.pi
    -- Build finite extension by induction on remaining dimension `finrank - card`.
    have hspan_all : evalSubmoduleLE V (i + 1) ≤
        Submodule.span K ((fun e : σ →₀ ℕ => evalOnLinearMap V (monomial e 1)) ''
          {e : σ →₀ ℕ | e.degree ≤ i + 1}) := by
      rintro _ ⟨P, hP, rfl⟩
      rw [SetLike.mem_coe, mem_restrictTotalDegree] at hP
      rw [P.as_sum, map_sum]
      refine Submodule.sum_mem _ fun e he => ?_
      have hde : e.degree ≤ i + 1 := (totalDegree_monomial_le_of_mem_support he).trans hP
      rw [show monomial e (P.coeff e) = P.coeff e • monomial e 1 by simp [smul_monomial], map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, hde, rfl⟩)
    -- Use strong induction on `finrank K (V → K) - M.card`.
    suffices haux : ∀ k (M : Finset (σ →₀ ℕ)),
        Mprev ⊆ M →
        (∀ e ∈ M, e.degree ≤ i + 1) →
        LinearIndependent K (fun e : M => evalOnLinearMap V (monomial e.1 1)) →
        Module.finrank K (V → K) - M.card ≤ k →
        ∃ Mnext : Finset (σ →₀ ℕ),
          Mprev ⊆ Mnext ∧
          (∀ e ∈ Mnext, e.degree ≤ i + 1) ∧
          LinearIndependent K (fun e : Mnext => evalOnLinearMap V (monomial e.1 1)) ∧
          evalSubmoduleLE V (i + 1) ≤
            Submodule.span K ((fun e => evalOnLinearMap V (monomial e 1)) ''
              (Mnext : Set (σ →₀ ℕ))) by
      exact haux (Module.finrank K (V → K) - Mprev.card) Mprev Subset.rfl
        (fun e he => (hdeg e he).trans (Nat.le_succ i)) hli le_rfl
    intro k
    induction k with
    | zero =>
      intro M hsub hMdeg hMli hk
      refine ⟨M, hsub, hMdeg, hMli, ?_⟩
      have hcard_le : M.card ≤ Module.finrank K (V → K) := by
        simpa using hMli.fintype_card_le_finrank
      have hcard_eq : M.card = Module.finrank K (V → K) := by omega
      have htop : Submodule.span K
          ((fun e => evalOnLinearMap V (monomial e 1)) '' (M : Set (σ →₀ ℕ))) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hrange : ((fun e => evalOnLinearMap V (monomial e 1)) '' (M : Set (σ →₀ ℕ))) =
            Set.range (fun e : M => evalOnLinearMap V (monomial e.1 1)) := by ext y; simp
        rw [hrange, finrank_span_eq_card hMli, Fintype.card_coe, hcard_eq]
      rw [htop]
      exact le_top
    | succ k ih =>
      intro M hsub hMdeg hMli hk
      by_cases hle : evalSubmoduleLE V (i + 1) ≤
          Submodule.span K ((fun e => evalOnLinearMap V (monomial e 1)) '' (M : Set (σ →₀ ℕ)))
      · exact ⟨M, hsub, hMdeg, hMli, hle⟩
      · have hex : ∃ e : σ →₀ ℕ, e.degree ≤ i + 1 ∧
            evalOnLinearMap V (monomial e 1) ∉
              Submodule.span K ((fun e => evalOnLinearMap V (monomial e 1)) ''
                (M : Set (σ →₀ ℕ))) := by
          by_contra hall
          push Not at hall
          apply hle
          exact hspan_all.trans (Submodule.span_le.mpr (by
            rintro _ ⟨e, he, rfl⟩
            exact hall e he))
        obtain ⟨e₀, he₀deg, he₀not⟩ := hex
        have he₀notM : e₀ ∉ M := fun h =>
          he₀not (Submodule.subset_span ⟨e₀, Finset.mem_coe.mpr h, rfl⟩)
        let M' := insert e₀ M
        have hM'li : LinearIndependent K (fun e : M' => evalOnLinearMap V (monomial e.1 1)) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hsum_split :
              c ⟨e₀, Finset.mem_insert_self _ _⟩ • evalOnLinearMap V (monomial e₀ 1) +
                ∑ e : M, c ⟨e.1, Finset.mem_insert_of_mem e.2⟩ •
                  evalOnLinearMap V (monomial e.1 1) = 0 := by
            have h1 : (∑ e : M', c e • evalOnLinearMap V (monomial e.1 1)) =
                ∑ e ∈ M'.attach, c e • evalOnLinearMap V (monomial e.1 1) := rfl
            rw [← hc, h1]
            let g : (σ →₀ ℕ) → (V → K) := fun e =>
              if h : e ∈ M' then c ⟨e, h⟩ • evalOnLinearMap V (monomial e 1) else 0
            have hconv : (∑ e ∈ M'.attach, c e • evalOnLinearMap V (monomial e.1 1)) =
                ∑ e ∈ M', g e := by
              rw [← Finset.sum_attach (s := M') (f := g)]
              refine Finset.sum_congr rfl fun e _ => ?_
              simp [g, e.2]
            rw [hconv, Finset.sum_insert he₀notM]
            congr 1
            · simp [g, M']
            · rw [← Finset.sum_attach (s := M) (f := g)]
              refine Finset.sum_congr rfl fun e _ => ?_
              simp [g, M', e.2]
          have hc0 : c ⟨e₀, Finset.mem_insert_self _ _⟩ = 0 := by
            by_contra hne
            have hmem : evalOnLinearMap V (monomial e₀ 1) ∈
                Submodule.span K ((fun e => evalOnLinearMap V (monomial e 1)) ''
                  (M : Set (σ →₀ ℕ))) := by
              have hsolve : evalOnLinearMap V (monomial e₀ 1) =
                  (-(c ⟨e₀, Finset.mem_insert_self _ _⟩)⁻¹) •
                    ∑ e : M, c ⟨e.1, Finset.mem_insert_of_mem e.2⟩ •
                      evalOnLinearMap V (monomial e.1 1) := by
                have hneg : c ⟨e₀, Finset.mem_insert_self _ _⟩ •
                    evalOnLinearMap V (monomial e₀ 1) =
                    -(∑ e : M, c ⟨e.1, Finset.mem_insert_of_mem e.2⟩ •
                      evalOnLinearMap V (monomial e.1 1)) :=
                  eq_neg_of_add_eq_zero_left hsum_split
                calc evalOnLinearMap V (monomial e₀ 1)
                    = (c ⟨e₀, Finset.mem_insert_self _ _⟩)⁻¹ •
                        (c ⟨e₀, Finset.mem_insert_self _ _⟩ •
                          evalOnLinearMap V (monomial e₀ 1)) := by
                        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
                  _ = (c ⟨e₀, Finset.mem_insert_self _ _⟩)⁻¹ •
                        (-(∑ e : M, c ⟨e.1, Finset.mem_insert_of_mem e.2⟩ •
                          evalOnLinearMap V (monomial e.1 1))) := by rw [hneg]
                  _ = _ := by rw [smul_neg, neg_smul]
              rw [hsolve]
              refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ => ?_)
              exact Submodule.smul_mem _ _
                (Submodule.subset_span ⟨e.1, Finset.mem_coe.mpr e.2, rfl⟩)
            exact he₀not hmem
          rw [hc0, zero_smul, zero_add] at hsum_split
          have hrest := Fintype.linearIndependent_iff.mp hMli
            (fun e : M => c ⟨e.1, Finset.mem_insert_of_mem e.2⟩) hsum_split
          intro i
          rcases Finset.mem_insert.mp i.2 with hi | hi
          · convert hc0
          · exact hrest ⟨i.1, hi⟩
        have hM'card : M'.card = M.card + 1 := Finset.card_insert_of_notMem he₀notM
        exact ih M' (hsub.trans (Finset.subset_insert _ _))
          (fun e he => by
            rcases Finset.mem_insert.mp he with rfl | h
            · exact he₀deg
            · exact hMdeg e h)
          hM'li (by omega)
  -- Inductively build `M_j` for `j = 0, ..., d`.
  have hchain : ∀ j : ℕ, ∃ M : Finset (σ →₀ ℕ),
      (∀ e ∈ M, e.degree ≤ j) ∧
      LinearIndependent K (fun e : M => evalOnLinearMap V (monomial e.1 1)) ∧
      ∀ i ≤ j, evalSubmoduleLE V i ≤
        Submodule.span K ((fun e => evalOnLinearMap V (monomial e 1)) ''
          {e ∈ (M : Set (σ →₀ ℕ)) | e.degree ≤ i}) := by
    intro j
    induction j with
    | zero =>
      by_cases hVe : V = ∅
      · refine ⟨∅, by simp, linearIndependent_empty_type, fun i hi => ?_⟩
        intro f _
        have hf : f = 0 := funext fun v => False.elim (by simpa [hVe] using v.2)
        simp [hf]
      · obtain ⟨v₀, hv₀⟩ := Set.nonempty_iff_ne_empty.mpr hVe
        refine ⟨{0}, by simp, ?_, fun i hi => ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro c hc a
          have h0 : a = ⟨0, Finset.mem_singleton_self 0⟩ :=
            Subtype.ext (Finset.mem_singleton.mp a.2)
          subst h0
          have hval := congrFun hc ⟨v₀, hv₀⟩
          have hdef : c default = 0 := by simpa [evalOnLinearMap] using hval
          exact hdef
        · have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
          subst hi0
          rintro _ ⟨P, hP, rfl⟩
          rw [SetLike.mem_coe, mem_restrictTotalDegree] at hP
          have hPeq : P = C (P.coeff 0) := by
            ext e
            by_cases he : e = 0
            · subst he; simp
            · have hpos : 0 < e.degree := by
                rcases Finsupp.support_nonempty_iff.mpr he with ⟨x, hx⟩
                have : 0 < e x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
                have hle : e x ≤ e.degree :=
                  Finset.single_le_sum (f := fun y => e y) (fun _ _ => Nat.zero_le _) hx
                omega
              have hnot : e ∉ P.support := fun hmem => by
                have := (totalDegree_monomial_le_of_mem_support hmem).trans hP
                omega
              rw [Finsupp.notMem_support_iff.mp hnot, coeff_C,
                ite_eq_right_iff.mpr fun h => (he h.symm).elim]
          rw [hPeq, show C (P.coeff 0) = P.coeff 0 • monomial 0 (1 : K) by
            simp [smul_eq_C_mul], map_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, ⟨by simp, by simp⟩, rfl⟩)
    | succ j ih =>
      obtain ⟨Mj, hdegj, hlij, hspanj⟩ := ih
      obtain ⟨Mj1, hsub, hdegj1, hlij1, hspanj1⟩ := hstep j Mj hdegj hlij
      refine ⟨Mj1, hdegj1, hlij1, fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · refine (hspanj i (Nat.lt_succ_iff.mp hlt)).trans (Submodule.span_mono ?_)
        rintro _ ⟨e, ⟨heM, hed⟩, rfl⟩
        exact ⟨e, ⟨Finset.mem_coe.mpr (hsub (Finset.mem_coe.mp heM)), hed⟩, rfl⟩
      · refine hspanj1.trans (Submodule.span_mono ?_)
        rintro _ ⟨e, heM, rfl⟩
        exact ⟨e, ⟨heM, hdegj1 e (Finset.mem_coe.mp heM)⟩, rfl⟩
  obtain ⟨M, hMdeg, hMli, hMspan⟩ := hchain d
  have htop : Submodule.span K
      ((fun e => evalOnLinearMap V (monomial e 1)) '' (M : Set (σ →₀ ℕ))) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    obtain ⟨P, hPdeg, hPext⟩ := hd f
    have hfmem : f ∈ evalSubmoduleLE V d :=
      ⟨P, by rw [SetLike.mem_coe, mem_restrictTotalDegree]; exact hPdeg,
      funext hPext⟩
    exact (hMspan d le_rfl hfmem) |> fun h => Submodule.span_mono (by
      rintro _ ⟨e, ⟨heM, _⟩, rfl⟩; exact ⟨e, heM, rfl⟩) h
  refine ⟨M, hMli, fun i => ?_, fun f => ?_⟩
  · by_cases hi : i ≤ d
    · exact hMspan i hi
    · push Not at hi
      refine le_trans le_top ?_
      rw [← htop]
      refine Submodule.span_mono ?_
      rintro _ ⟨e, heM, rfl⟩
      exact ⟨e, ⟨heM, (hMdeg e (Finset.mem_coe.mp heM)).trans hi.le⟩, rfl⟩
  · have hfmem : f ∈ Submodule.span K
        (Set.range fun e : M => evalOnLinearMap V (monomial e.1 1)) := by
      have : Set.range (fun e : M => evalOnLinearMap V (monomial e.1 1)) =
          (fun e => evalOnLinearMap V (monomial e 1)) '' (M : Set (σ →₀ ℕ)) := by
        ext y; simp
      rw [this, htop]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hfmem
    obtain ⟨c, hc⟩ := hfmem
    exact ⟨c, hc.symm⟩

/-- For a degree-respecting monomial basis `M` of `V`, a finite `G ⊆ vanishingIdeal V` is a
Macaulay basis of `vanishingIdeal V` if and only if every monomial decomposes modulo `G` into
basis monomials from `M` without increasing total degree. -/
private theorem isMacaulayBasis_of_monomial_decomp {V : Set (σ → K)}
    {M : Finset (σ →₀ ℕ)}
    (hMli : LinearIndependent K (fun e : M => evalOnLinearMap V (monomial e.1 1)))
    {G : Set (MvPolynomial σ K)} (hGfin : G.Finite) (hGI : G ⊆ vanishingIdeal V)
    (hdecomp : ∀ e : σ →₀ ℕ,
      ∃ (c : M → K) (h : MvPolynomial σ K →₀ MvPolynomial σ K),
        (h.support : Set (MvPolynomial σ K)) ⊆ G ∧
        monomial e 1 =
          (∑ s : M, C (c s) * monomial s.1 1) + ∑ g ∈ h.support, h g * g ∧
        (∀ s : M, c s ≠ 0 → s.1.degree ≤ e.degree) ∧
        (∀ g ∈ h.support, (h g * g).totalDegree ≤ e.degree)) :
    IsMacaulayBasis G (vanishingIdeal V) := by
  classical
  let Gf : Finset (MvPolynomial σ K) := hGfin.toFinset
  rw [show G = (Gf : Set (MvPolynomial σ K)) from (Set.Finite.coe_toFinset hGfin).symm] at *
  rw [isMacaulayBasis_coe_iff]
  refine ⟨hGI, fun P hP => ?_⟩
  choose cM hM hMsupp hMsum hMcdeg hMhdeg using hdecomp
  let coeffPoly : MvPolynomial σ K → MvPolynomial σ K := fun g =>
    ∑ e ∈ P.support, C (P.coeff e) * hM e g
  let basisCoeff : M → K := fun s => ∑ e ∈ P.support, P.coeff e * cM e s
  have hPeq : P = (∑ s : M, C (basisCoeff s) * monomial s.1 1) +
      ∑ g ∈ Gf, coeffPoly g * g := by
    calc P = ∑ e ∈ P.support, C (P.coeff e) * monomial e 1 := by
            conv_lhs => rw [P.as_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [C_mul_monomial, mul_one]
      _ = ∑ e ∈ P.support, C (P.coeff e) *
            ((∑ s : M, C (cM e s) * monomial s.1 1) + ∑ g ∈ (hM e).support, hM e g * g) := by
            refine Finset.sum_congr rfl fun e _ => by rw [hMsum e]
      _ = (∑ e ∈ P.support, ∑ s : M, C (P.coeff e * cM e s) * monomial s.1 1) +
            ∑ e ∈ P.support, ∑ g ∈ Gf, C (P.coeff e) * hM e g * g := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun s _ => ?_
              rw [← mul_assoc, ← map_mul]
            · refine Finset.sum_congr rfl fun e _ => ?_
              rw [← Finset.sum_subset (s₁ := (hM e).support) (s₂ := Gf)
                (fun g hg => Finset.mem_coe.mp (hMsupp e hg))
                (fun g _ hgn => by simp [Finsupp.notMem_support_iff.mp hgn])]
              refine Finset.sum_congr rfl fun g _ => by ring
      _ = (∑ s : M, C (basisCoeff s) * monomial s.1 1) +
            ∑ g ∈ Gf, coeffPoly g * g := by
            congr 1
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => ?_
              simp [basisCoeff, map_sum, Finset.sum_mul]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun g _ => ?_
              simp [coeffPoly, Finset.sum_mul]
  -- Evaluate on `V` to show `basisCoeff = 0`.
  have hzero : ∑ s : M, basisCoeff s • evalOnLinearMap V (monomial s.1 1) = 0 := by
    funext v
    have hPv : eval v.1 P = 0 := hP v.1 v.2
    have hGv : eval v.1 (∑ g ∈ Gf, coeffPoly g * g) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun g hg => ?_
      rw [map_mul, hGI (Finset.mem_coe.mpr hg) v.1 v.2, mul_zero]
    have hev := congrArg (eval v.1) hPeq
    rw [hPv, map_add, hGv, add_zero, map_sum] at hev
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, evalOnLinearMap,
      LinearMap.coe_mk, AddHom.coe_mk]
    simpa [eval_C, map_mul] using hev.symm
  have hbc : ∀ s : M, basisCoeff s = 0 := Fintype.linearIndependent_iff.mp hMli basisCoeff hzero
  refine ⟨coeffPoly, ?_, ?_⟩
  · rw [hPeq]
    have h0 : ∑ s : M, C (basisCoeff s) * monomial s.1 1 = 0 :=
      Finset.sum_eq_zero fun s _ => by simp [hbc s]
    rw [h0, zero_add]
  · intro g hg
    rw [show coeffPoly g * g = ∑ e ∈ P.support, C (P.coeff e) * (hM e g * g) by
      simp [coeffPoly, Finset.sum_mul, mul_assoc]]
    refine (totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro e he
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    by_cases hge : g ∈ (hM e).support
    · exact (hMhdeg e g hge).trans (totalDegree_monomial_le_of_mem_support he)
    · simp [Finsupp.notMem_support_iff.mp hge]

/-- Converse decomposition: any Macaulay basis of `vanishingIdeal V` decomposes every monomial
into basis monomials from `M` plus `G`-terms without increasing total degree. -/
private theorem exists_monomial_decomp_of_isMacaulayBasis {V : Set (σ → K)}
    {M : Finset (σ →₀ ℕ)}
    (hMspan : ∀ i, evalSubmoduleLE V i ≤
      Submodule.span K ((fun e : σ →₀ ℕ => evalOnLinearMap V (monomial e 1)) ''
        {e ∈ (M : Set (σ →₀ ℕ)) | e.degree ≤ i}))
    {G : Set (MvPolynomial σ K)} (hG : IsMacaulayBasis G (vanishingIdeal V)) (e : σ →₀ ℕ) :
    ∃ (c : M → K) (h : MvPolynomial σ K →₀ MvPolynomial σ K),
      (h.support : Set (MvPolynomial σ K)) ⊆ G ∧
      monomial e 1 =
        (∑ s : M, C (c s) * monomial s.1 1) + ∑ g ∈ h.support, h g * g ∧
      (∀ s : M, c s ≠ 0 → s.1.degree ≤ e.degree) ∧
      (∀ g ∈ h.support, (h g * g).totalDegree ≤ e.degree) := by
  classical
  have hmem : evalOnLinearMap V (monomial e 1) ∈ evalSubmoduleLE V e.degree :=
    ⟨monomial e 1,
      by rw [SetLike.mem_coe, mem_restrictTotalDegree]; exact totalDegree_monomial_le e 1, rfl⟩
  have hsp := hMspan e.degree hmem
  let Mle : Finset (σ →₀ ℕ) := M.filter fun s => s.degree ≤ e.degree
  have hsp' : evalOnLinearMap V (monomial e 1) ∈
      Submodule.span K (Set.range fun s : Mle => evalOnLinearMap V (monomial s.1 1)) := by
    convert hsp using 2
    ext y
    simp [Mle]
  rw [Submodule.mem_span_range_iff_exists_fun] at hsp'
  obtain ⟨c₀, hc₀⟩ := hsp'
  let c : M → K := fun s => if hs : s.1 ∈ Mle then c₀ ⟨s.1, hs⟩ else 0
  let R : MvPolynomial σ K := ∑ s : M, C (c s) * monomial s.1 1
  have hRdeg : R.totalDegree ≤ e.degree := by
    refine (totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro s _
    by_cases hs : s.1 ∈ Mle
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_monomial_le s.1 1).trans (Finset.mem_filter.mp hs).2
    · simp [c, hs]
  have hdiff_van : monomial e 1 - R ∈ vanishingIdeal V := by
    intro x hx
    rw [map_sub, sub_eq_zero]
    have hval := congrFun hc₀ ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evalOnLinearMap,
      LinearMap.coe_mk, AddHom.coe_mk] at hval
    rw [← hval]
    simp only [R, map_sum, map_mul, eval_C]
    rw [← Finset.sum_subset (s₁ := Mle.attach.map
      ⟨fun s : {x // x ∈ Mle} => (⟨s.1, (Finset.mem_filter.mp s.2).1⟩ : M),
      fun a b h => Subtype.ext (congrArg (Subtype.val : M → σ →₀ ℕ) h)⟩) (Finset.subset_univ _)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun s _ => ?_
      change c₀ s * eval x (monomial s.1 1) =
        c ⟨s.1, (Finset.mem_filter.mp s.2).1⟩ * eval x (monomial s.1 1)
      simp [c]
    · intro s _ hs
      have hnot : s.1 ∉ Mle := by
        intro hmem'
        exact hs (Finset.mem_map.mpr ⟨⟨s.1, hmem'⟩, Finset.mem_attach _ _, rfl⟩)
      simp only [c, dite_eq_right_iff.mpr fun h => (hnot h).elim, zero_mul]
  obtain ⟨h, hsupp, hsum, hdeg⟩ := hG.2.2 (monomial e 1 - R) hdiff_van
  have hdiff_deg : (monomial e 1 - R).totalDegree ≤ e.degree :=
    (totalDegree_sub _ _).trans (max_le (totalDegree_monomial_le e 1) hRdeg)
  refine ⟨c, h, hsupp, ?_, ?_, ?_⟩
  · have : monomial e 1 = R + (monomial e 1 - R) := by ring
    rw [this, hsum]
  · intro s hcs
    by_contra hlt
    have : s.1 ∉ Mle := fun hmem' => hlt (Finset.mem_filter.mp hmem').2
    exact hcs (by simp [c, this])
  · intro g hg
    exact (hdeg g hg).trans hdiff_deg

end FieldInterpolation

/-! ### Subadditivity under Cartesian products -/

section ProductSubadditivity

variable {σ₁ σ₂ K : Type*} [Field K]

/-- Total degree is preserved under variable renaming along an injective map. -/
private theorem totalDegree_rename_le {σ τ R' : Type*} [CommSemiring R']
    (f : σ → τ) (P : MvPolynomial σ R') :
    (rename f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro e he
  rw [rename_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  rw [degree_mapDomain_eq]
  exact Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ n => n) he

/-- Linear independence of tensor products of linearly independent function families on
`V₁ × V₂`. -/
private theorem linearIndependent_prod_monomials {V₁ : Set (σ₁ → K)} {V₂ : Set (σ₂ → K)}
    {M₁ : Finset (σ₁ →₀ ℕ)} {M₂ : Finset (σ₂ →₀ ℕ)}
    (h₁ : LinearIndependent K (fun e : M₁ => evalOnLinearMap V₁ (monomial e.1 1)))
    (h₂ : LinearIndependent K (fun e : M₂ => evalOnLinearMap V₂ (monomial e.1 1))) :
    LinearIndependent K (fun p : M₁ × M₂ =>
      evalOnLinearMap (prodSet V₁ V₂)
        (monomial (Finsupp.mapDomain Sum.inl p.1.1 + Finsupp.mapDomain Sum.inr p.2.1) 1)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hstep1 : ∀ (v₂ : V₂) (e₁ : M₁),
      ∑ e₂ : M₂, c (e₁, e₂) * eval v₂.1 (monomial e₂.1 1) = 0 := by
    intro v₂
    refine Fintype.linearIndependent_iff.mp h₁
      (fun e₁ => ∑ e₂ : M₂, c (e₁, e₂) * eval v₂.1 (monomial e₂.1 1)) ?_
    funext v₁
    have hv : Sum.elim v₁.1 v₂.1 ∈ prodSet V₁ V₂ := by
      refine ⟨?_, ?_⟩
      · simp [Function.comp_def]
      · simp [Function.comp_def]
    have hval := congrFun hc ⟨Sum.elim v₁.1 v₂.1, hv⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, evalOnLinearMap,
      LinearMap.coe_mk, AddHom.coe_mk] at hval ⊢
    rw [Fintype.sum_prod_type] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    have heval : eval (Sum.elim v₁.1 v₂.1)
        (monomial (Finsupp.mapDomain Sum.inl e₁.1 + Finsupp.mapDomain Sum.inr e₂.1) (1 : K)) =
        eval v₁.1 (monomial e₁.1 1) * eval v₂.1 (monomial e₂.1 1) := by
      rw [← mul_one (1 : K), ← monomial_mul_monomial, map_mul,
        ← rename_monomial Sum.inl, ← rename_monomial Sum.inr,
        eval_rename, eval_rename]
      simp [Function.comp_def]
    rw [heval]; ring
  intro ⟨e₁, e₂⟩
  have hstep2 : ∀ e₂' : M₂, c (e₁, e₂') = 0 :=
    Fintype.linearIndependent_iff.mp h₂ (fun e₂' => c (e₁, e₂')) (by
      funext v₂
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evalOnLinearMap] using hstep1 v₂ e₁)
  exact hstep2 e₂

/-- **Subadditivity of Macaulay bases under Cartesian products.** If `G₁` and `G₂` are Macaulay
bases of `vanishingIdeal V₁` and `vanishingIdeal V₂` for finite subsets `V₁ ⊆ (σ₁ → K)` and
`V₂ ⊆ (σ₂ → K)` over a field `K`, then `rename Sum.inl '' G₁ ∪ rename Sum.inr '' G₂` is a
Macaulay basis of `vanishingIdeal (prodSet V₁ V₂)`. -/
theorem IsMacaulayBasis.prod {V₁ : Set (σ₁ → K)} {V₂ : Set (σ₂ → K)}
    (hV₁ : V₁.Finite) (hV₂ : V₂.Finite)
    {G₁ : Set (MvPolynomial σ₁ K)} {G₂ : Set (MvPolynomial σ₂ K)}
    (hG₁ : IsMacaulayBasis G₁ (vanishingIdeal V₁))
    (hG₂ : IsMacaulayBasis G₂ (vanishingIdeal V₂)) :
    IsMacaulayBasis (rename Sum.inl '' G₁ ∪ rename Sum.inr '' G₂)
      (vanishingIdeal (prodSet V₁ V₂)) := by
  classical
  obtain ⟨M₁, hM₁li, hM₁span, _⟩ := exists_degreeRespecting_monomial_basis hV₁
  obtain ⟨M₂, hM₂li, hM₂span, _⟩ := exists_degreeRespecting_monomial_basis hV₂
  let emb : M₁ × M₂ ↪ (σ₁ ⊕ σ₂ →₀ ℕ) :=
    ⟨fun p => Finsupp.mapDomain Sum.inl p.1.1 + Finsupp.mapDomain Sum.inr p.2.1, by
      intro p q hpq
      have h1 : p.1.1 = q.1.1 := by
        ext i
        have := congrArg (fun f : σ₁ ⊕ σ₂ →₀ ℕ => f (Sum.inl i)) hpq
        have hinl : ∀ a : σ₁ →₀ ℕ, (Finsupp.mapDomain (Sum.inl (β := σ₂)) a) (Sum.inl i) = a i :=
          fun a => mapDomain_apply_of_inj Sum.inl_injective a i
        have hinr : ∀ b : σ₂ →₀ ℕ, (Finsupp.mapDomain (Sum.inr (α := σ₁)) b) (Sum.inl i) = 0 :=
          fun b => mapDomain_apply_of_notMem_range _ (by simp)
        simpa [hinl, hinr] using this
      have h2 : p.2.1 = q.2.1 := by
        ext j
        have := congrArg (fun f : σ₁ ⊕ σ₂ →₀ ℕ => f (Sum.inr j)) hpq
        have hinr : ∀ b : σ₂ →₀ ℕ, (Finsupp.mapDomain (Sum.inr (α := σ₁)) b) (Sum.inr j) = b j :=
          fun b => mapDomain_apply_of_inj Sum.inr_injective b j
        have hinl : ∀ a : σ₁ →₀ ℕ, (Finsupp.mapDomain (Sum.inl (β := σ₂)) a) (Sum.inr j) = 0 :=
          fun a => mapDomain_apply_of_notMem_range _ (by simp)
        simpa [hinl, hinr] using this
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
  let M₁₂ : Finset (σ₁ ⊕ σ₂ →₀ ℕ) := Finset.univ.map emb
  have hM₁₂li : LinearIndependent K (fun e : M₁₂ => evalOnLinearMap (prodSet V₁ V₂)
      (monomial e.1 1)) := by
    let eqv : M₁₂ ≃ M₁ × M₂ :=
      Equiv.ofBijective (fun e => (Finset.mem_map.mp e.2).choose)
        ⟨fun a b hab => by
          have ha := (Finset.mem_map.mp a.2).choose_spec.2
          have hb := (Finset.mem_map.mp b.2).choose_spec.2
          exact Subtype.ext (ha.symm.trans ((congrArg emb hab).trans hb)),
         fun p => ⟨⟨emb p, Finset.mem_map.mpr ⟨p, Finset.mem_univ p, rfl⟩⟩,
           emb.injective (Finset.mem_map.mp (Finset.mem_map.mpr
             ⟨p, Finset.mem_univ p, rfl⟩)).choose_spec.2⟩⟩
    have heqv_eq : ∀ e : M₁₂, emb (eqv e) = e.1 := fun e =>
      (Finset.mem_map.mp e.2).choose_spec.2
    have hli_prod := linearIndependent_prod_monomials hM₁li hM₂li
    convert hli_prod.comp eqv eqv.injective using 1
    funext e
    dsimp [Function.comp]
    rw [← heqv_eq e]
    rfl
  let G₁₂ : Set (MvPolynomial (σ₁ ⊕ σ₂) K) := rename Sum.inl '' G₁ ∪ rename Sum.inr '' G₂
  have hG₁₂fin : G₁₂.Finite := (hG₁.finite.image _).union (hG₂.finite.image _)
  have hG₁₂I : G₁₂ ⊆ vanishingIdeal (prodSet V₁ V₂) := by
    rintro _ (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) x hx
    · rw [eval_rename]; exact hG₁.subset hg _ hx.1
    · rw [eval_rename]; exact hG₂.subset hg _ hx.2
  refine isMacaulayBasis_of_monomial_decomp hM₁₂li hG₁₂fin hG₁₂I fun e => ?_
  -- Split exponent `e` into `e₁` on `σ₁` and `e₂` on `σ₂`.
  let e₁ : σ₁ →₀ ℕ := e.comapDomain Sum.inl (Sum.inl_injective.injOn)
  let e₂ : σ₂ →₀ ℕ := e.comapDomain Sum.inr (Sum.inr_injective.injOn)
  have he_split : e = Finsupp.mapDomain Sum.inl e₁ + Finsupp.mapDomain Sum.inr e₂ := by
    ext x
    cases x with
    | inl i =>
      rw [Finsupp.add_apply, mapDomain_apply_of_inj Sum.inl_injective,
        mapDomain_apply_of_notMem_range _ (by simp), add_zero]
      rfl
    | inr j =>
      rw [Finsupp.add_apply, mapDomain_apply_of_notMem_range _ (by simp),
        mapDomain_apply_of_inj Sum.inr_injective, zero_add]
      rfl
  have he_deg : e₁.degree + e₂.degree = e.degree := by
    have h1 : (Finsupp.mapDomain (Sum.inl (β := σ₂)) e₁).degree = e₁.degree :=
      degree_mapDomain_eq _ _
    have h2 : (Finsupp.mapDomain (Sum.inr (α := σ₁)) e₂).degree = e₂.degree :=
      degree_mapDomain_eq _ _
    rw [he_split, map_add, h1, h2]
  obtain ⟨c₁, h₁, h₁supp, h₁sum, h₁cdeg, h₁hdeg⟩ :=
    exists_monomial_decomp_of_isMacaulayBasis hM₁span hG₁ e₁
  obtain ⟨c₂, h₂, h₂supp, h₂sum, h₂cdeg, h₂hdeg⟩ :=
    exists_monomial_decomp_of_isMacaulayBasis hM₂span hG₂ e₂
  let S₁ : MvPolynomial (σ₁ ⊕ σ₂) K :=
    rename Sum.inl (∑ s : M₁, C (c₁ s) * monomial s.1 1)
  let S₂ : MvPolynomial (σ₁ ⊕ σ₂) K :=
    rename Sum.inr (∑ s : M₂, C (c₂ s) * monomial s.1 1)
  let T₂ : MvPolynomial (σ₁ ⊕ σ₂) K :=
    rename Sum.inr (monomial e₂ 1)
  have hS₁deg : S₁.totalDegree ≤ e₁.degree := by
    refine (totalDegree_rename_le _ _).trans ((totalDegree_finsetSum _ _).trans ?_)
    rw [Finset.sup_le_iff]
    intro s _
    by_cases hcs : c₁ s = 0
    · simp [hcs]
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_monomial_le s.1 1).trans (h₁cdeg s hcs)
  have hT₂deg : T₂.totalDegree ≤ e₂.degree :=
    (totalDegree_rename_le _ _).trans (totalDegree_monomial_le e₂ 1)
  -- Define `c₁₂ : M₁₂ → K` and `h₁₂ : MvPolynomial (σ₁ ⊕ σ₂) K →₀ MvPolynomial (σ₁ ⊕ σ₂) K`.
  let G₁₂f : Finset (MvPolynomial (σ₁ ⊕ σ₂) K) := hG₁₂fin.toFinset
  let h₁_lift : MvPolynomial (σ₁ ⊕ σ₂) K →₀ MvPolynomial (σ₁ ⊕ σ₂) K :=
    h₁.support.sum fun g => Finsupp.single (rename Sum.inl g) (rename Sum.inl (h₁ g) * T₂)
  let h₂_lift : MvPolynomial (σ₁ ⊕ σ₂) K →₀ MvPolynomial (σ₁ ⊕ σ₂) K :=
    h₂.support.sum fun g => Finsupp.single (rename Sum.inr g) (S₁ * rename Sum.inr (h₂ g))
  let h₁₂ := h₁_lift + h₂_lift
  have h₁_lift_supp : (h₁_lift.support : Set (MvPolynomial (σ₁ ⊕ σ₂) K)) ⊆
      rename Sum.inl '' G₁ := by
    intro q hq
    obtain ⟨g, hg, hqg⟩ := mem_support_finset_sum hq
    have heq : q = rename Sum.inl g :=
      Finset.mem_singleton.mp (Finsupp.support_single_subset hqg)
    exact heq ▸ ⟨g, h₁supp hg, rfl⟩
  have h₂_lift_supp : (h₂_lift.support : Set (MvPolynomial (σ₁ ⊕ σ₂) K)) ⊆
      rename Sum.inr '' G₂ := by
    intro q hq
    obtain ⟨g, hg, hqg⟩ := mem_support_finset_sum hq
    have heq : q = rename Sum.inr g :=
      Finset.mem_singleton.mp (Finsupp.support_single_subset hqg)
    exact heq ▸ ⟨g, h₂supp hg, rfl⟩
  have h₁₂_supp : (h₁₂.support : Set (MvPolynomial (σ₁ ⊕ σ₂) K)) ⊆ G₁₂ := by
    intro q hq
    rcases Finset.mem_union.mp (Finsupp.support_add hq) with hq1 | hq2
    · exact Or.inl (h₁_lift_supp hq1)
    · exact Or.inr (h₂_lift_supp hq2)
  -- Helper: linear combination of `h₁_lift` and `h₂_lift`.
  have h₁_lift_sum : ∑ q ∈ h₁_lift.support, h₁_lift q * q =
      (rename Sum.inl (∑ g ∈ h₁.support, h₁ g * g)) * T₂ := by
    rw [map_sum, Finset.sum_mul]
    have hlin : ∀ (s : Finset (MvPolynomial σ₁ K))
        (f : MvPolynomial σ₁ K → MvPolynomial (σ₁ ⊕ σ₂) K),
        (∑ q ∈ (s.sum fun g => Finsupp.single (rename Sum.inl g) (f g)).support,
          (s.sum fun g => Finsupp.single (rename Sum.inl g) (f g)) q * q) =
        ∑ g ∈ s, f g * rename Sum.inl g := by
      intro s f
      have : ∀ (F : MvPolynomial (σ₁ ⊕ σ₂) K →₀ MvPolynomial (σ₁ ⊕ σ₂) K),
          ∑ q ∈ F.support, F q * q = Finsupp.linearCombination _ id F := fun F => by
        simp [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
      rw [this, map_sum]
      simp [Finsupp.linearCombination_single, smul_eq_mul]
    rw [hlin]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_mul]; ring
  have h₂_lift_sum : ∑ q ∈ h₂_lift.support, h₂_lift q * q =
      S₁ * rename Sum.inr (∑ g ∈ h₂.support, h₂ g * g) := by
    rw [map_sum, Finset.mul_sum]
    have hlin : ∀ (s : Finset (MvPolynomial σ₂ K))
        (f : MvPolynomial σ₂ K → MvPolynomial (σ₁ ⊕ σ₂) K),
        (∑ q ∈ (s.sum fun g => Finsupp.single (rename Sum.inr g) (f g)).support,
          (s.sum fun g => Finsupp.single (rename Sum.inr g) (f g)) q * q) =
        ∑ g ∈ s, f g * rename Sum.inr g := by
      intro s f
      have : ∀ (F : MvPolynomial (σ₁ ⊕ σ₂) K →₀ MvPolynomial (σ₁ ⊕ σ₂) K),
          ∑ q ∈ F.support, F q * q = Finsupp.linearCombination _ id F := fun F => by
        simp [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
      rw [this, map_sum]
      simp [Finsupp.linearCombination_single, smul_eq_mul]
    rw [hlin]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_mul]; ring
  have h₁₂_sum : ∑ q ∈ h₁₂.support, h₁₂ q * q =
      (rename Sum.inl (∑ g ∈ h₁.support, h₁ g * g)) * T₂ +
      S₁ * rename Sum.inr (∑ g ∈ h₂.support, h₂ g * g) := by
    have : ∀ (F : MvPolynomial (σ₁ ⊕ σ₂) K →₀ MvPolynomial (σ₁ ⊕ σ₂) K),
        ∑ q ∈ F.support, F q * q = Finsupp.linearCombination _ id F := fun F => by
      simp [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
    rw [this h₁₂, map_add, ← this h₁_lift, ← this h₂_lift, h₁_lift_sum, h₂_lift_sum]
  -- Product expansion of `monomial e 1`.
  let c₁₂ : M₁₂ → K := fun s =>
    let p := (Finset.mem_map.mp s.2).choose
    c₁ p.1 * c₂ p.2
  have hS₁S₂ : S₁ * S₂ = ∑ s : M₁₂, C (c₁₂ s) * monomial s.1 1 := by
    have h1 : S₁ = ∑ s₁ : M₁, C (c₁ s₁) * monomial (Finsupp.mapDomain Sum.inl s₁.1) 1 := by
      simp [S₁, map_sum, map_mul, rename_monomial]
    have h2 : S₂ = ∑ s₂ : M₂, C (c₂ s₂) * monomial (Finsupp.mapDomain Sum.inr s₂.1) 1 := by
      simp [S₂, map_sum, map_mul, rename_monomial]
    rw [h1, h2, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    symm
    let eqv : M₁₂ ≃ M₁ × M₂ :=
      Equiv.ofBijective (fun s => (Finset.mem_map.mp s.2).choose)
        ⟨fun a b hab => by
          have ha := (Finset.mem_map.mp a.2).choose_spec.2
          have hb := (Finset.mem_map.mp b.2).choose_spec.2
          exact Subtype.ext (ha.symm.trans ((congrArg emb hab).trans hb)),
         fun p => ⟨⟨emb p, Finset.mem_map.mpr ⟨p, Finset.mem_univ p, rfl⟩⟩,
           emb.injective (Finset.mem_map.mp (Finset.mem_map.mpr
             ⟨p, Finset.mem_univ p, rfl⟩)).choose_spec.2⟩⟩
    refine Fintype.sum_equiv eqv _ _ fun s => ?_
    have hs : emb (eqv s) = s.1 := (Finset.mem_map.mp s.2).choose_spec.2
    change C (c₁ (eqv s).1 * c₂ (eqv s).2) * monomial s.1 1 = _
    rw [← hs, map_mul]
    have hemb : emb (eqv s) = Finsupp.mapDomain (Sum.inl (β := σ₂)) (eqv s).1.1 +
        Finsupp.mapDomain (Sum.inr (α := σ₁)) (eqv s).2.1 := rfl
    rw [hemb]
    rw [show monomial (Finsupp.mapDomain (Sum.inl (β := σ₂)) (eqv s).1.1 +
        Finsupp.mapDomain (Sum.inr (α := σ₁)) (eqv s).2.1) (1 : K) =
        monomial (Finsupp.mapDomain (Sum.inl (β := σ₂)) (eqv s).1.1) 1 *
        monomial (Finsupp.mapDomain (Sum.inr (α := σ₁)) (eqv s).2.1) 1 by
          rw [monomial_mul_monomial, one_mul]]
    ring
  refine ⟨c₁₂, h₁₂, h₁₂_supp, ?_, ?_, ?_⟩
  · have hmon : monomial e (1 : K) = rename Sum.inl (monomial e₁ 1) * T₂ := by
      dsimp only [T₂]
      rw [rename_monomial, rename_monomial, monomial_mul_monomial, one_mul, ← he_split]
    rw [hmon, h₁sum, map_add, add_mul, h₁₂_sum, ← hS₁S₂]
    have hT₂eq : T₂ = S₂ + rename Sum.inr (∑ g ∈ h₂.support, h₂ g * g) := by
      simp only [T₂, S₂]
      rw [h₂sum, map_add]
    rw [show S₁ * T₂ = S₁ * S₂ + S₁ * rename Sum.inr (∑ g ∈ h₂.support, h₂ g * g) by
      rw [hT₂eq, mul_add]]
    ring
  · intro s hcs
    let p := (Finset.mem_map.mp s.2).choose
    have hp : emb p = s.1 := (Finset.mem_map.mp s.2).choose_spec.2
    have h1ne : c₁ p.1 ≠ 0 := left_ne_zero_of_mul hcs
    have h2ne : c₂ p.2 ≠ 0 := right_ne_zero_of_mul hcs
    have hd1 : p.1.1.degree ≤ e₁.degree := h₁cdeg p.1 h1ne
    have hd2 : p.2.1.degree ≤ e₂.degree := h₂cdeg p.2 h2ne
    rw [← hp, ← he_deg]
    have hemb : emb p = Finsupp.mapDomain (Sum.inl (β := σ₂)) p.1.1 +
        Finsupp.mapDomain (Sum.inr (α := σ₁)) p.2.1 := rfl
    rw [hemb, map_add]
    have ha : (Finsupp.mapDomain (Sum.inl (β := σ₂)) p.1.1).degree = p.1.1.degree :=
      degree_mapDomain_eq _ _
    have hb : (Finsupp.mapDomain (Sum.inr (α := σ₁)) p.2.1).degree = p.2.1.degree :=
      degree_mapDomain_eq _ _
    omega
  · intro q _
    have hterm1 : (h₁_lift q * q).totalDegree ≤ e.degree := by
      have heval : h₁_lift q * q = ∑ g ∈ h₁.support,
          (Finsupp.single (rename Sum.inl g) (rename Sum.inl (h₁ g) * T₂) q) * q := by
        simp [h₁_lift, finsupp_sum_apply, Finset.sum_mul]
      rw [heval]
      refine (totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro g hg
      by_cases hqg : rename Sum.inl g = q
      · subst hqg
        rw [Finsupp.single_eq_same]
        rw [show rename Sum.inl (h₁ g) * T₂ * rename Sum.inl g =
            rename Sum.inl (h₁ g * g) * T₂ by rw [map_mul]; ring]
        refine (totalDegree_mul _ _).trans ?_
        have hd1 : (rename (Sum.inl (β := σ₂)) (h₁ g * g)).totalDegree ≤ e₁.degree :=
          (totalDegree_rename_le _ _).trans (h₁hdeg g hg)
        omega
      · rw [Finsupp.single_eq_of_ne (Ne.symm hqg), zero_mul, totalDegree_zero]
        exact Nat.zero_le _
    have hterm2 : (h₂_lift q * q).totalDegree ≤ e.degree := by
      have heval : h₂_lift q * q = ∑ g ∈ h₂.support,
          (Finsupp.single (rename Sum.inr g) (S₁ * rename Sum.inr (h₂ g)) q) * q := by
        simp [h₂_lift, finsupp_sum_apply, Finset.sum_mul]
      rw [heval]
      refine (totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro g hg
      by_cases hqg : rename Sum.inr g = q
      · subst hqg
        rw [Finsupp.single_eq_same]
        rw [show S₁ * rename Sum.inr (h₂ g) * rename Sum.inr g =
            S₁ * rename Sum.inr (h₂ g * g) by rw [map_mul]; ring]
        refine (totalDegree_mul _ _).trans ?_
        have hd2 : (rename (Sum.inr (α := σ₁)) (h₂ g * g)).totalDegree ≤ e₂.degree :=
          (totalDegree_rename_le _ _).trans (h₂hdeg g hg)
        omega
      · rw [Finsupp.single_eq_of_ne (Ne.symm hqg), zero_mul, totalDegree_zero]
        exact Nat.zero_le _
    rw [show h₁₂ q * q = h₁_lift q * q + h₂_lift q * q by
      simp [h₁₂, add_mul]]
    exact (totalDegree_add _ _).trans (max_le hterm1 hterm2)

/-- Subadditivity of extension degree under Cartesian products. -/
theorem HasExtensionDegreeLE.prod {V₁ : Set (σ₁ → K)} {V₂ : Set (σ₂ → K)}
    (hV₁ : V₁.Finite) {d₁ d₂ : ℕ}
    (h₁ : HasExtensionDegreeLE V₁ d₁) (h₂ : HasExtensionDegreeLE V₂ d₂) :
    HasExtensionDegreeLE (prodSet V₁ V₂) (d₁ + d₂) := by
  classical
  intro f
  let s₁ := hV₁.toFinset
  have hind : ∀ u ∈ s₁, ∃ P : MvPolynomial σ₁ K, P.totalDegree ≤ d₁ ∧
      ∀ v : V₁, eval v.1 P = if v.1 = u then 1 else 0 := by
    intro u _
    exact h₁ (fun v => if v.1 = u then 1 else 0)
  choose indP hindP_deg hindP_eval using hind
  have hslice : ∀ u : {u // u ∈ s₁}, ∃ Q : MvPolynomial σ₂ K, Q.totalDegree ≤ d₂ ∧
      ∀ v : V₂, eval v.1 Q = f ⟨Sum.elim u.1 v.1, ⟨by
        simpa [Function.comp] using hV₁.mem_toFinset.mp u.2,
        by simp⟩⟩ := by
    intro u
    exact h₂ (fun v => f ⟨Sum.elim u.1 v.1, ⟨by
      simpa [Function.comp] using hV₁.mem_toFinset.mp u.2,
      by simp⟩⟩)
  choose sliceQ hsliceQ_deg hsliceQ_eval using hslice
  refine ⟨∑ u ∈ s₁.attach, rename Sum.inl (indP u.1 u.2) * rename Sum.inr (sliceQ u), ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro u _
    refine (totalDegree_mul _ _).trans ?_
    exact Nat.add_le_add ((totalDegree_rename_le _ _).trans (hindP_deg u.1 u.2))
      ((totalDegree_rename_le _ _).trans (hsliceQ_deg u))
  · intro x
    have hx₁ : x.1 ∘ Sum.inl ∈ s₁ := hV₁.mem_toFinset.mpr x.2.1
    rw [map_sum, Finset.sum_eq_single ⟨x.1 ∘ Sum.inl, hx₁⟩]
    · rw [map_mul, eval_rename, eval_rename]
      have h1 := hindP_eval (x.1 ∘ Sum.inl) hx₁ ⟨x.1 ∘ Sum.inl, x.2.1⟩
      have h2 := hsliceQ_eval ⟨x.1 ∘ Sum.inl, hx₁⟩ ⟨x.1 ∘ Sum.inr, x.2.2⟩
      simp only [ite_true] at h1
      rw [h1, one_mul, h2]
      congr 1
      apply Subtype.ext
      funext s
      cases s <;> rfl
    · intro u _ hne
      rw [map_mul, eval_rename]
      have h1 := hindP_eval u.1 u.2 ⟨x.1 ∘ Sum.inl, x.2.1⟩
      have hne' : x.1 ∘ Sum.inl ≠ u.1 := fun h => hne (Subtype.ext h.symm)
      simp [h1, hne']
    · intro h
      exact (h (Finset.mem_attach _ _)).elim

theorem extensionDegree_prod_le {V₁ : Set (σ₁ → K)} {V₂ : Set (σ₂ → K)}
    (hV₁ : V₁.Finite) (hV₂ : V₂.Finite) :
    extensionDegree (prodSet V₁ V₂) ≤ extensionDegree V₁ + extensionDegree V₂ :=
  extensionDegree_le <|
    (hasExtensionDegreeLE_extensionDegree (exists_hasExtensionDegreeLE_of_finite hV₁)).prod hV₁
      (hasExtensionDegreeLE_extensionDegree (exists_hasExtensionDegreeLE_of_finite hV₂))

/-- Variable equivalence preserves `IsMacaulayBasis` and `extensionDegree`. -/
theorem isMacaulayBasis_renameEquiv {σ τ : Type*} (e : σ ≃ τ) {V : Set (σ → K)}
    {G : Set (MvPolynomial σ K)} (hG : IsMacaulayBasis G (vanishingIdeal V)) :
    IsMacaulayBasis ((rename e) '' G) (vanishingIdeal ((fun x : τ → K => x ∘ e) ⁻¹' V)) := by
  classical
  have hdeg_eq : ∀ P : MvPolynomial σ K, (rename e P).totalDegree = P.totalDegree := fun P =>
    le_antisymm (totalDegree_rename_le e P) <| by
      have := totalDegree_rename_le e.symm (rename e P)
      simpa [rename_rename] using this
  refine ⟨hG.finite.image _, ?_, fun P hP => ?_⟩
  · rintro _ ⟨g, hg, rfl⟩ x hx
    rw [eval_rename]
    exact hG.subset hg (x ∘ e) hx
  · have hP' : rename e.symm P ∈ vanishingIdeal V := by
      intro y hy
      rw [eval_rename]
      have hy' : (y ∘ e.symm) ∘ e ∈ V := by
        simpa [Function.comp_def] using hy
      exact hP (y ∘ e.symm) hy'
    obtain ⟨h, hsupp, hsum, hdeg⟩ := hG.2.2 (rename e.symm P) hP'
    let h' : MvPolynomial τ K →₀ MvPolynomial τ K :=
      h.support.sum fun g => Finsupp.single (rename e g) (rename e (h g))
    have h'supp : (h'.support : Set _) ⊆ (rename e) '' G := by
      intro q hq
      obtain ⟨g, hg, hqg⟩ := mem_support_finset_sum hq
      have heq : q = rename e g :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hqg)
      exact heq ▸ ⟨g, hsupp hg, rfl⟩
    refine ⟨h', h'supp, ?_, ?_⟩
    · have hlin : ∀ (F : MvPolynomial τ K →₀ MvPolynomial τ K),
          ∑ q ∈ F.support, F q * q = Finsupp.linearCombination _ id F := fun F => by
        simp [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
      rw [hlin, map_sum]
      simp only [Finsupp.linearCombination_single, id_eq, smul_eq_mul]
      have hback : P = rename e (rename e.symm P) := by simp [rename_rename]
      rw [hback, hsum, map_sum]
      refine Finset.sum_congr rfl fun g _ => map_mul (rename e) (h g) g
    · intro q hq
      obtain ⟨g₀, hg₀, hqg₀⟩ := mem_support_finset_sum hq
      have heq : q = rename e g₀ :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hqg₀)
      subst heq
      have hval : h' (rename e g₀) = rename e (h g₀) := by
        simp only [h', finsupp_sum_apply]
        rw [Finset.sum_eq_single g₀]
        · simp
        · intro g _ hne
          have hne' : rename e g ≠ rename e g₀ := fun heq =>
            hne ((renameEquiv K e).injective heq)
          exact Finsupp.single_eq_of_ne hne'.symm
        · intro hnot; exact (hnot hg₀).elim
      rw [hval, ← map_mul, hdeg_eq]
      exact (hdeg g₀ hg₀).trans (totalDegree_rename_le e.symm P)

theorem hasExtensionDegreeLE_reindex {σ τ : Type*} (e : σ ≃ τ) {V : Set (σ → K)} {d : ℕ}
    (h : HasExtensionDegreeLE V d) :
    HasExtensionDegreeLE ((fun x : τ → K => x ∘ e) ⁻¹' V) d := by
  intro f
  obtain ⟨P, hdeg, hext⟩ := h (fun v => f ⟨v.1 ∘ e.symm, by
    simp [Set.mem_preimage, Function.comp_def]⟩)
  refine ⟨rename e P, (totalDegree_rename_le e P).trans hdeg, fun v => ?_⟩
  rw [eval_rename]
  have := hext ⟨v.1 ∘ e, v.2⟩
  simpa [Function.comp_def] using this

end ProductSubadditivity

end CslibFrontier.MvPolynomial
