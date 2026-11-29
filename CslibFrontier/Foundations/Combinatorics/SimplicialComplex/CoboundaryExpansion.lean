module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Abelian Coboundary Expansion on Finite Simplicial Complexes

This module develops canonical top-face-induced probability weights, non-abelian `0`- and
`1`-cochains with coefficients in an arbitrary multiplicative group `G`, non-abelian coboundary
operators (`d_{-1}`, `d_0`, `d_1`), weighted Hamming distances to coboundaries, link coboundary
expansion (`Expands0`, `Expands1`, `IsCoboundaryExpander`), and the theorem that every complete
`d`-simplex (`d ≥ 2`) is a `1`-coboundary expander with coefficients in any group `G`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `CslibFrontier.SimplicialComplex.completeSimplex`: the complete simplicial complex on a finite
  vertex set `V`.
- `CslibFrontier.SimplicialComplex.link`: the link of a face `σ` in a simplicial complex `K`.
- `CslibFrontier.SimplicialComplex.facesOfDim`, `CslibFrontier.SimplicialComplex.faceWeight`,
  `CslibFrontier.SimplicialComplex.faceSetNorm`: dimension slices, canonical face weights induced
  by the uniform distribution on top faces, and weighted face-set norms.
- `CslibFrontier.SimplicialComplex.Cochain1`: antisymmetric `G`-valued `1`-cochains on `K`.
- `CslibFrontier.SimplicialComplex.coboundary0`, `CslibFrontier.SimplicialComplex.coboundary1`:
  the non-abelian `0`- and `1`-coboundary operators.
- `CslibFrontier.SimplicialComplex.Expands0`, `CslibFrontier.SimplicialComplex.Expands1`,
  `CslibFrontier.SimplicialComplex.IsCoboundaryExpander`: non-abelian coboundary expansion.

## Main results

- `CslibFrontier.SimplicialComplex.sum_faceWeight_eq_one`: face weights on `k`-faces sum to `1`.
- `CslibFrontier.SimplicialComplex.isCocycle0_of_isCoboundary0` and
  `CslibFrontier.SimplicialComplex.isCocycle1_of_isCoboundary1`: every coboundary is a cocycle.
- `CslibFrontier.SimplicialComplex.completeSimplex_expands0_one`,
  `CslibFrontier.SimplicialComplex.completeSimplex_expands1_one`, and
  `CslibFrontier.SimplicialComplex.completeSimplex_isCoboundaryExpander_one`: every complete
  simplex is a `1`-coboundary expander over any multiplicative group `G`.
-/

public section

namespace CslibFrontier.SimplicialComplex

open Finset PreAbstractSimplicialComplex

section WeightsAndLinks

variable {ι : Type*}

/-- The complete simplicial complex on a finite vertex set `V`, consisting of all nonempty
subsets of `V`. -/
def completeSimplex (V : Finset ι) : PreAbstractSimplicialComplex ι where
  faces := {σ | σ.Nonempty ∧ σ ⊆ V}
  isRelLowerSet_faces := fun {_} ⟨hne, hsub⟩ ↦ ⟨hne, fun _ hle hne' ↦ ⟨hne', hle.trans hsub⟩⟩

/-- Membership in `completeSimplex V`. -/
theorem mem_completeSimplex {V σ : Finset ι} :
    σ ∈ completeSimplex V ↔ σ.Nonempty ∧ σ ⊆ V :=
  Iff.rfl

/-- The face set of `completeSimplex V` is finite. -/
theorem finite_faces_completeSimplex (V : Finset ι) : (completeSimplex V).faces.Finite :=
  V.powerset.finite_toSet.subset fun _ h ↦ Finset.mem_powerset.mpr h.2

/-- The link of a finite set `σ` in a simplicial complex `K`: all nonempty faces `τ` disjoint from
`σ` whose union `τ ∪ σ` belongs to `K`. -/
def link [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    PreAbstractSimplicialComplex ι where
  faces := {τ | τ.Nonempty ∧ Disjoint τ σ ∧ τ ∪ σ ∈ K}
  isRelLowerSet_faces := fun {_} ⟨hne, hdisj, hunion⟩ ↦
    ⟨hne, fun _ hle hne' ↦ ⟨hne', Disjoint.mono_left hle hdisj,
      (K.isRelLowerSet_faces hunion).2 (Finset.union_subset_union_left hle)
        (hne'.mono Finset.subset_union_left)⟩⟩

/-- Membership in `link K σ`. -/
theorem mem_link [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {σ τ : Finset ι} :
    τ ∈ link K σ ↔ τ.Nonempty ∧ Disjoint τ σ ∧ τ ∪ σ ∈ K :=
  Iff.rfl

/-- Every face of `link K σ` belongs to `K`. -/
theorem link_le [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    link K σ ≤ K := by
  intro τ ⟨hne, _, hunion⟩
  exact (K.isRelLowerSet_faces hunion).2 Finset.subset_union_left hne

/-- The link of `σ` in `completeSimplex V` is `completeSimplex (V \ σ)` whenever `σ ⊆ V`. -/
theorem link_completeSimplex [DecidableEq ι] {V σ : Finset ι} (hσV : σ ⊆ V) :
    link (completeSimplex V) σ = completeSimplex (V \ σ) := by
  ext τ
  change τ ∈ link (completeSimplex V) σ ↔ τ ∈ completeSimplex (V \ σ)
  rw [mem_link, mem_completeSimplex, mem_completeSimplex]
  constructor
  · rintro ⟨hne, hdisj, _, hunion⟩
    refine ⟨hne, fun x hx ↦ Finset.mem_sdiff.mpr
      ⟨hunion (Finset.mem_union_left _ hx), Finset.disjoint_left.mp hdisj hx⟩⟩
  · rintro ⟨hne, hsub⟩
    refine ⟨hne, Finset.disjoint_left.mpr fun x hx hxσ ↦ (Finset.mem_sdiff.mp (hsub hx)).2 hxσ,
      hne.mono Finset.subset_union_left,
      Finset.union_subset (hsub.trans Finset.sdiff_subset) hσV⟩

/-- The finite set of `k`-dimensional faces (cardinality `k + 1`) of a finite complex. -/
noncomputable def facesOfDim (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite)
    (k : ℕ) : Finset (Finset ι) :=
  (hfin.subset (show {σ | σ ∈ K ∧ σ.card = k + 1} ⊆ K.faces from fun _ h ↦ h.1)).toFinset

/-- Membership in `facesOfDim`. -/
theorem mem_facesOfDim {K : PreAbstractSimplicialComplex ι} {hfin : K.faces.Finite}
    {k : ℕ} {σ : Finset ι} :
    σ ∈ facesOfDim K hfin k ↔ σ ∈ K ∧ σ.card = k + 1 := by
  simp [facesOfDim]

/-- The finite set of `d`-dimensional cofaces containing `σ`. -/
noncomputable def topCofaces (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite)
    (d : ℕ) (σ : Finset ι) : Finset (Finset ι) := by
  classical
  exact (facesOfDim K hfin d).filter (fun τ ↦ σ ⊆ τ)

/-- Membership in `topCofaces`. -/
theorem mem_topCofaces {K : PreAbstractSimplicialComplex ι} {hfin : K.faces.Finite}
    {d : ℕ} {σ τ : Finset ι} :
    τ ∈ topCofaces K hfin d σ ↔ τ ∈ K ∧ τ.card = d + 1 ∧ σ ⊆ τ := by
  classical
  simp [topCofaces, mem_facesOfDim, and_assoc]

/-- Canonical top-face-induced probability weight of `σ` relative to `d`-dimensional faces. -/
noncomputable def faceWeight (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite)
    (d : ℕ) (σ : Finset ι) : ℝ :=
  ((topCofaces K hfin d σ).card : ℝ) /
    ((Nat.choose (d + 1) σ.card : ℝ) * ((facesOfDim K hfin d).card : ℝ))

/-- `faceWeight` is nonnegative. -/
theorem faceWeight_nonneg (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite)
    (d : ℕ) (σ : Finset ι) : 0 ≤ faceWeight K hfin d σ := by
  unfold faceWeight
  positivity

/-- Double counting top cofaces over `k`-faces. -/
theorem sum_card_topCofaces {K : PreAbstractSimplicialComplex ι} {hfin : K.faces.Finite}
    {d k : ℕ} :
    ∑ σ ∈ facesOfDim K hfin k, (topCofaces K hfin d σ).card =
      Nat.choose (d + 1) (k + 1) * (facesOfDim K hfin d).card := by
  classical
  have h1 : ∀ σ ∈ facesOfDim K hfin k,
      (topCofaces K hfin d σ).card =
        ∑ τ ∈ facesOfDim K hfin d, if σ ⊆ τ then 1 else 0 := by
    intro σ _
    rw [topCofaces, Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ τ ∈ facesOfDim K hfin d,
      (∑ σ ∈ facesOfDim K hfin k, if σ ⊆ τ then 1 else 0) = Nat.choose (d + 1) (k + 1) := by
    intro τ hτ
    obtain ⟨hτK, hτc⟩ := mem_facesOfDim.mp hτ
    rw [← Finset.card_filter]
    have heq : (facesOfDim K hfin k).filter (fun σ ↦ σ ⊆ τ) = τ.powersetCard (k + 1) := by
      ext σ
      simp only [Finset.mem_filter, mem_facesOfDim, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, hc⟩, hsub⟩; exact ⟨hsub, hc⟩
      · rintro ⟨hsub, hc⟩
        exact ⟨⟨(K.isRelLowerSet_faces hτK).2 hsub (Finset.card_pos.mp (by omega)), hc⟩, hsub⟩
    rw [heq, Finset.card_powersetCard, hτc]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Face weights on `k`-dimensional faces sum to `1` whenever `k ≤ d` and `K(d)` is nonempty. -/
theorem sum_faceWeight_eq_one {K : PreAbstractSimplicialComplex ι} {hfin : K.faces.Finite}
    {d k : ℕ} (hk : k ≤ d) (hne : (facesOfDim K hfin d).Nonempty) :
    ∑ σ ∈ facesOfDim K hfin k, faceWeight K hfin d σ = 1 := by
  have hcard : ∀ σ ∈ facesOfDim K hfin k,
      faceWeight K hfin d σ =
        ((topCofaces K hfin d σ).card : ℝ) /
          ((Nat.choose (d + 1) (k + 1) : ℝ) * ((facesOfDim K hfin d).card : ℝ)) := by
    intro σ hσ
    rw [faceWeight, (mem_facesOfDim.mp hσ).2]
  rw [Finset.sum_congr rfl hcard, ← Finset.sum_div, ← Nat.cast_sum, sum_card_topCofaces,
    Nat.cast_mul]
  have hcpos : (0 : ℝ) < Nat.choose (d + 1) (k + 1) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hdpos : (0 : ℝ) < (facesOfDim K hfin d).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  exact div_self (mul_pos hcpos hdpos).ne'

/-- On `completeSimplex V` with `V.card = d + 1`, every nonempty subset `σ ⊆ V` has uniform weight
`1 / Nat.choose (d + 1) σ.card`. -/
theorem faceWeight_completeSimplex {V : Finset ι} {d : ℕ} (hV : V.card = d + 1)
    {σ : Finset ι} (hσV : σ ⊆ V) :
    faceWeight (completeSimplex V) (finite_faces_completeSimplex V) d σ =
      1 / (Nat.choose (d + 1) σ.card : ℝ) := by
  classical
  have htop : facesOfDim (completeSimplex V) (finite_faces_completeSimplex V) d = {V} := by
    ext τ
    simp only [mem_facesOfDim, mem_completeSimplex, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hsub⟩, hcard⟩
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    · rintro rfl
      exact ⟨⟨Finset.card_pos.mp (by omega), Finset.Subset.refl _⟩, hV⟩
  have hcof : topCofaces (completeSimplex V) (finite_faces_completeSimplex V) d σ = {V} := by
    ext τ
    simp only [mem_topCofaces, mem_completeSimplex, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hsub⟩, hcard, _⟩
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    · rintro rfl
      exact ⟨⟨Finset.card_pos.mp (by omega), Finset.Subset.refl _⟩, hV, hσV⟩
  unfold faceWeight
  rw [htop, hcof, Finset.card_singleton, Nat.cast_one, mul_one]

/-- Weighted norm of a finite set of faces. -/
noncomputable def faceSetNorm (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite)
    (d : ℕ) (S : Finset (Finset ι)) : ℝ :=
  ∑ σ ∈ S, faceWeight K hfin d σ

/-- `faceSetNorm` is nonnegative. -/
theorem faceSetNorm_nonneg (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite)
    (d : ℕ) (S : Finset (Finset ι)) : 0 ≤ faceSetNorm K hfin d S :=
  Finset.sum_nonneg fun σ _ ↦ faceWeight_nonneg K hfin d σ

/-- `faceSetNorm` of the empty set is `0`. -/
@[simp]
theorem faceSetNorm_empty (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite)
    (d : ℕ) : faceSetNorm K hfin d ∅ = 0 := by
  simp [faceSetNorm]

end WeightsAndLinks

section NonAbelianCochains

variable {ι : Type*} [DecidableEq ι]

/-- An antisymmetric `G`-valued `1`-cochain on a simplicial complex `K`, equal to `1` on the
diagonal and on non-edges. -/
@[ext]
structure Cochain1 (K : PreAbstractSimplicialComplex ι) (G : Type*) [Group G] where
  /-- Underlying value on ordered pairs of vertices. -/
  toFun : ι → ι → G
  /-- Antisymmetry `F v u = (F u v)⁻¹`. -/
  symm' : ∀ u v : ι, toFun v u = (toFun u v)⁻¹
  /-- Canonical identity value off edges of `K`. -/
  eq_one_of_notMem' : ∀ u v : ι, u = v ∨ ({u, v} : Finset ι) ∉ K → toFun u v = 1

instance (K : PreAbstractSimplicialComplex ι) (G : Type*) [Group G] :
    CoeFun (Cochain1 K G) (fun _ ↦ ι → ι → G) where
  coe := Cochain1.toFun

/-- The identically trivial `1`-cochain. -/
@[expose]
def Cochain1.trivial (K : PreAbstractSimplicialComplex ι) (G : Type*) [Group G] :
    Cochain1 K G where
  toFun _ _ := 1
  symm' _ _ := by simp
  eq_one_of_notMem' _ _ _ := rfl

instance (K : PreAbstractSimplicialComplex ι) (G : Type*) [Group G] :
    Inhabited (Cochain1 K G) :=
  ⟨Cochain1.trivial K G⟩

variable {G : Type*} [Group G]

/-- Antisymmetry of a `1`-cochain. -/
theorem Cochain1.symm {K : PreAbstractSimplicialComplex ι} (F : Cochain1 K G) (u v : ι) :
    F v u = (F u v)⁻¹ :=
  F.symm' u v

/-- A `1`-cochain equals `1` on equal vertices or non-edges. -/
theorem Cochain1.eq_one_of_notMem {K : PreAbstractSimplicialComplex ι} (F : Cochain1 K G)
    {u v : ι} (h : u = v ∨ ({u, v} : Finset ι) ∉ K) : F u v = 1 :=
  F.eq_one_of_notMem' u v h

/-- A `1`-cochain equals `1` on the diagonal. -/
@[simp]
theorem Cochain1.apply_self {K : PreAbstractSimplicialComplex ι} (F : Cochain1 K G) (u : ι) :
    F u u = 1 :=
  F.eq_one_of_notMem (Or.inl rfl)

/-- The `(-1)`-coboundary operator sending `g : G` to the constant `0`-cochain `v ↦ g`. -/
def coboundaryNegOne (g : G) : ι → G := fun _ ↦ g

/-- The `0`-coboundary operator `(d_0 f)(u, v) = f u * (f v)⁻¹` on edges `{u, v} ∈ K`. -/
noncomputable def coboundary0 (K : PreAbstractSimplicialComplex ι) (f : ι → G) : Cochain1 K G where
  toFun u v := by
    classical
    exact if u ≠ v ∧ ({u, v} : Finset ι) ∈ K then f u * (f v)⁻¹ else 1
  symm' u v := by
    classical
    have hp : ({v, u} : Finset ι) = {u, v} := Finset.pair_comm v u
    by_cases h : u ≠ v ∧ ({u, v} : Finset ι) ∈ K
    · have h' : v ≠ u ∧ ({v, u} : Finset ι) ∈ K := ⟨h.1.symm, hp.symm ▸ h.2⟩
      simp [h, h']
    · have h' : ¬(v ≠ u ∧ ({v, u} : Finset ι) ∈ K) := fun ⟨a, b⟩ ↦ h ⟨a.symm, hp ▸ b⟩
      simp [h, h']
  eq_one_of_notMem' u v h := by
    classical
    rcases h with rfl | hnot <;> simp [hnot]

/-- Value of `coboundary0 K f` on an edge `{u, v} ∈ K` with `u ≠ v`. -/
theorem coboundary0_apply {K : PreAbstractSimplicialComplex ι} (f : ι → G) {u v : ι}
    (hne : u ≠ v) (hmem : ({u, v} : Finset ι) ∈ K) :
    coboundary0 K f u v = f u * (f v)⁻¹ := by
  classical
  change (if u ≠ v ∧ ({u, v} : Finset ι) ∈ K then f u * (f v)⁻¹ else 1) = _
  simp [hne, hmem]

/-- The `1`-coboundary triple product `(d_1 F)(u, v, w) = F u v * F v w * F w u`. -/
def coboundary1 {K : PreAbstractSimplicialComplex ι} (F : Cochain1 K G) (u v w : ι) : G :=
  F u v * F v w * F w u

/-- Predicate that a `0`-cochain is a `0`-coboundary. -/
def IsCoboundary0 (K : PreAbstractSimplicialComplex ι) (f : ι → G) : Prop :=
  ∃ g : G, ∀ v : ι, ({v} : Finset ι) ∈ K → f v = g

/-- Predicate that a `0`-cochain is a `0`-cocycle (`d_0 f = 1`). -/
def IsCocycle0 (K : PreAbstractSimplicialComplex ι) (f : ι → G) : Prop :=
  coboundary0 K f = Cochain1.trivial K G

/-- Predicate that a `1`-cochain is a `1`-coboundary (`F = d_0 ψ`). -/
def IsCoboundary1 (K : PreAbstractSimplicialComplex ι) (F : Cochain1 K G) : Prop :=
  ∃ ψ : ι → G, F = coboundary0 K ψ

/-- Predicate that `d_1 F` is trivial on a `2`-face `t`. -/
def IsCoboundary1TrivialAt {K : PreAbstractSimplicialComplex ι} (F : Cochain1 K G)
    (t : Finset ι) : Prop :=
  ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t, u ≠ v → v ≠ w → u ≠ w → coboundary1 F u v w = 1

/-- Predicate that a `1`-cochain is a `1`-cocycle (`d_1 F = 1` on all `2`-faces). -/
def IsCocycle1 (K : PreAbstractSimplicialComplex ι) (F : Cochain1 K G) : Prop :=
  ∀ t ∈ K, t.card = 3 → IsCoboundary1TrivialAt F t

/-- Every `0`-coboundary is a `0`-cocycle. -/
theorem isCocycle0_of_isCoboundary0 {K : PreAbstractSimplicialComplex ι} {f : ι → G}
    (hf : IsCoboundary0 K f) : IsCocycle0 K f := by
  obtain ⟨g, hg⟩ := hf
  apply Cochain1.ext
  funext u v
  by_cases h : u ≠ v ∧ ({u, v} : Finset ι) ∈ K
  · have hu : ({u} : Finset ι) ∈ K := (K.isRelLowerSet_faces h.2).2
      (Finset.singleton_subset_iff.mpr (by simp)) (Finset.singleton_nonempty u)
    have hv : ({v} : Finset ι) ∈ K := (K.isRelLowerSet_faces h.2).2
      (Finset.singleton_subset_iff.mpr (by simp)) (Finset.singleton_nonempty v)
    change coboundary0 K f u v = Cochain1.trivial K G u v
    rw [coboundary0_apply f h.1 h.2, hg u hu, hg v hv, mul_inv_cancel]
    rfl
  · have hnot : u = v ∨ ({u, v} : Finset ι) ∉ K := by tauto
    change coboundary0 K f u v = Cochain1.trivial K G u v
    rw [(coboundary0 K f).eq_one_of_notMem hnot]
    rfl

/-- Every `1`-coboundary is a `1`-cocycle. -/
theorem isCocycle1_of_isCoboundary1 {K : PreAbstractSimplicialComplex ι} {F : Cochain1 K G}
    (hF : IsCoboundary1 K F) : IsCocycle1 K F := by
  obtain ⟨ψ, rfl⟩ := hF
  intro t htK _ u hu v hv w hw huv hvw huw
  have heuv : ({u, v} : Finset ι) ∈ K := (K.isRelLowerSet_faces htK).2
    (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)) (Finset.insert_nonempty _ _)
  have hevw : ({v, w} : Finset ι) ∈ K := (K.isRelLowerSet_faces htK).2
    (Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hw)) (Finset.insert_nonempty _ _)
  have hewu : ({w, u} : Finset ι) ∈ K := (K.isRelLowerSet_faces htK).2
    (Finset.insert_subset hw (Finset.singleton_subset_iff.mpr hu)) (Finset.insert_nonempty _ _)
  unfold coboundary1
  rw [coboundary0_apply ψ huv heuv, coboundary0_apply ψ hvw hevw,
    coboundary0_apply ψ huw.symm hewu]
  group

/-- The `0`-faces on which two `0`-cochains differ. -/
noncomputable def cochain0DiffSet (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite)
    (f g : ι → G) : Finset (Finset ι) := by
  classical
  exact (facesOfDim K hfin 0).filter (fun σ ↦ ∃ v ∈ σ, f v ≠ g v)

/-- Weighted Hamming distance between two `0`-cochains. -/
noncomputable def cochain0Dist (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite)
    (d : ℕ) (f g : ι → G) : ℝ :=
  faceSetNorm K hfin d (cochain0DiffSet K hfin f g)

/-- Weighted distance of a `0`-cochain to `0`-coboundaries. -/
noncomputable def cochain0DistToCoboundary (K : PreAbstractSimplicialComplex ι)
    (hfin : K.faces.Finite) (d : ℕ) (f : ι → G) : ℝ :=
  sInf {r : ℝ | ∃ g : G, r = cochain0Dist K hfin d f (coboundaryNegOne g)}

/-- The `1`-faces on which two `1`-cochains differ. -/
noncomputable def cochain1DiffSet (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite)
    (F H : Cochain1 K G) : Finset (Finset ι) := by
  classical
  exact (facesOfDim K hfin 1).filter (fun e ↦ ∃ u ∈ e, ∃ v ∈ e, F u v ≠ H u v)

/-- Weighted Hamming distance between two `1`-cochains. -/
noncomputable def cochain1Dist (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite)
    (d : ℕ) (F H : Cochain1 K G) : ℝ :=
  faceSetNorm K hfin d (cochain1DiffSet K hfin F H)

/-- Weighted norm of a `1`-cochain (`cochain1Dist F 1`). -/
noncomputable def cochain1Norm (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite)
    (d : ℕ) (F : Cochain1 K G) : ℝ :=
  cochain1Dist K hfin d F (Cochain1.trivial K G)

/-- Weighted distance of a `1`-cochain to `1`-coboundaries. -/
noncomputable def cochain1DistToCoboundary (K : PreAbstractSimplicialComplex ι)
    (hfin : K.faces.Finite) (d : ℕ) (F : Cochain1 K G) : ℝ :=
  sInf {r : ℝ | ∃ ψ : ι → G, r = cochain1Dist K hfin d F (coboundary0 K ψ)}

/-- The `2`-faces on which `d_1 F` is nontrivial. -/
noncomputable def coboundary1Support (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite)
    (F : Cochain1 K G) : Finset (Finset ι) := by
  classical
  exact (facesOfDim K hfin 2).filter (fun t ↦ ¬ IsCoboundary1TrivialAt F t)

/-- Weighted coboundary norm `‖d_1 F‖`. -/
noncomputable def coboundary1Norm (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite)
    (d : ℕ) (F : Cochain1 K G) : ℝ :=
  faceSetNorm K hfin d (coboundary1Support K hfin F)

omit [DecidableEq ι] [Group G] in
private theorem bddBelow_cochain0Dist (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite)
    (d : ℕ) (f : ι → G) :
    BddBelow {r : ℝ | ∃ g : G, r = cochain0Dist K hfin d f (coboundaryNegOne g)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨g, rfl⟩
  exact faceSetNorm_nonneg K hfin d _

private theorem bddBelow_cochain1Dist (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite)
    (d : ℕ) (F : Cochain1 K G) :
    BddBelow {r : ℝ | ∃ ψ : ι → G, r = cochain1Dist K hfin d F (coboundary0 K ψ)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨ψ, rfl⟩
  exact faceSetNorm_nonneg K hfin d _

end NonAbelianCochains

section Expansion

variable {ι : Type*} [DecidableEq ι]

/-- `0`-dimensional coboundary expansion: `ε * dist(f, B^0) ≤ ‖d_0 f‖`. -/
def Expands0 (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite) (d : ℕ)
    (G : Type*) [Group G] (ε : ℝ) : Prop :=
  ∀ f : ι → G, ε * cochain0DistToCoboundary K hfin d f ≤ cochain1Norm K hfin d (coboundary0 K f)

/-- `1`-dimensional coboundary expansion: `ε * dist(F, B^1) ≤ ‖d_1 F‖`. -/
def Expands1 (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite) (d : ℕ)
    (G : Type*) [Group G] (ε : ℝ) : Prop :=
  ∀ F : Cochain1 K G, ε * cochain1DistToCoboundary K hfin d F ≤ coboundary1Norm K hfin d F

/-- A finite `d`-dimensional simplicial complex `K` is an `ε`-coboundary expander over `G` if the
link of every face `σ` (including `σ = ∅`) with `σ.card + 2 ≤ d` `ε`-expands in dimensions `0`
and `1`. -/
def IsCoboundaryExpander (K : PreAbstractSimplicialComplex ι) (hfin : K.faces.Finite) (d : ℕ)
    (G : Type*) [Group G] (ε : ℝ) : Prop :=
  ∀ σ : Finset ι, (σ = ∅ ∨ σ ∈ K) → σ.card + 2 ≤ d →
    Expands0 (link K σ) (hfin.subset (link_le K σ)) (d - σ.card) G ε ∧
    Expands1 (link K σ) (hfin.subset (link_le K σ)) (d - σ.card) G ε

omit [DecidableEq ι] in
private theorem completeSimplex_faceSetNorm_eq {V : Finset ι} {d k : ℕ} (hV : V.card = d + 1)
    {S : Finset (Finset ι)} (hS : ∀ σ ∈ S, σ ⊆ V ∧ σ.card = k + 1) :
    faceSetNorm (completeSimplex V) (finite_faces_completeSimplex V) d S =
      (S.card : ℝ) / (Nat.choose (d + 1) (k + 1) : ℝ) := by
  unfold faceSetNorm
  have hwt : ∀ σ ∈ S,
      faceWeight (completeSimplex V) (finite_faces_completeSimplex V) d σ =
        1 / (Nat.choose (d + 1) (k + 1) : ℝ) := by
    intro σ hσ
    rw [faceWeight_completeSimplex hV (hS σ hσ).1, (hS σ hσ).2]
  rw [Finset.sum_congr rfl hwt, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Every complete `d`-simplex (`d ≥ 1`) `1`-expands in dimension `0` over any group `G`. -/
theorem completeSimplex_expands0_one {V : Finset ι} {d : ℕ} (hV : V.card = d + 1) (hd : 1 ≤ d)
    {G : Type*} [Group G] :
    Expands0 (completeSimplex V) (finite_faces_completeSimplex V) d G 1 := by
  classical
  intro f
  rw [one_mul]
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, _, hmin⟩ :=
    V.exists_min_image (fun u ↦ (V.filter (fun v ↦ f v ≠ f u)).card) hVne
  have hdist_le :
      cochain0DistToCoboundary (completeSimplex V) (finite_faces_completeSimplex V) d f ≤
        cochain0Dist (completeSimplex V) (finite_faces_completeSimplex V) d f
          (coboundaryNegOne (f u₀)) :=
    csInf_le (bddBelow_cochain0Dist _ _ _ _) ⟨f u₀, rfl⟩
  have hdist_val :
      cochain0Dist (completeSimplex V) (finite_faces_completeSimplex V) d f
        (coboundaryNegOne (f u₀)) =
        ((V.filter (fun v ↦ f v ≠ f u₀)).card : ℝ) / (d + 1 : ℝ) := by
    unfold cochain0Dist
    rw [completeSimplex_faceSetNorm_eq (k := 0) hV (fun σ hσ ↦ by
      obtain ⟨h1, _⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hK, hc⟩ := mem_facesOfDim.mp h1
      exact ⟨(mem_completeSimplex.mp hK).2, hc⟩)]
    have hcard :
        (cochain0DiffSet (completeSimplex V) (finite_faces_completeSimplex V) f
          (coboundaryNegOne (f u₀))).card = (V.filter (fun v ↦ f v ≠ f u₀)).card := by
      symm
      refine Finset.card_bij (fun v _ ↦ ({v} : Finset ι)) ?_ ?_ ?_
      · intro v hv
        obtain ⟨hvV, hne⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨mem_facesOfDim.mpr
          ⟨mem_completeSimplex.mpr ⟨Finset.singleton_nonempty v,
            Finset.singleton_subset_iff.mpr hvV⟩, rfl⟩, v, by simp, hne⟩
      · intro v₁ _ v₂ _ heq
        exact Finset.singleton_injective heq
      · intro σ hσ
        obtain ⟨h1, v, hv, hne⟩ := Finset.mem_filter.mp hσ
        obtain ⟨hK, hc⟩ := mem_facesOfDim.mp h1
        obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hc
        rw [Finset.mem_singleton.mp hv] at hne
        exact ⟨w, Finset.mem_filter.mpr ⟨(mem_completeSimplex.mp hK).2 (by simp), hne⟩, rfl⟩
    rw [hcard, Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
  set E := cochain1DiffSet (completeSimplex V) (finite_faces_completeSimplex V)
    (coboundary0 (completeSimplex V) f) (Cochain1.trivial (completeSimplex V) G)
  have hnorm_val :
      cochain1Norm (completeSimplex V) (finite_faces_completeSimplex V) d
        (coboundary0 (completeSimplex V) f) = (E.card : ℝ) / (Nat.choose (d + 1) 2 : ℝ) := by
    unfold cochain1Norm cochain1Dist
    exact completeSimplex_faceSetNorm_eq (k := 1) hV fun e he ↦ by
      obtain ⟨h1, _⟩ := Finset.mem_filter.mp he
      obtain ⟨hK, hc⟩ := mem_facesOfDim.mp h1
      exact ⟨(mem_completeSimplex.mp hK).2, hc⟩
  have hdouble :
      (d + 1) * (V.filter (fun v ↦ f v ≠ f u₀)).card ≤ 2 * E.card := by
    have hsum_le :
        (d + 1) * (V.filter (fun v ↦ f v ≠ f u₀)).card ≤
          ∑ u ∈ V, (V.filter (fun v ↦ f v ≠ f u)).card := by
      rw [← hV, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hmin
    have hsum_eq :
        ∑ u ∈ V, (V.filter (fun v ↦ f v ≠ f u)).card = 2 * E.card := by
      have hlhs :
          ∑ u ∈ V, (V.filter (fun v ↦ f v ≠ f u)).card =
            ((V ×ˢ V).filter (fun p : ι × ι ↦ f p.2 ≠ f p.1)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.card_filter]
      rw [hlhs]
      have hmap :
          ∀ p ∈ (V ×ˢ V).filter (fun p : ι × ι ↦ f p.2 ≠ f p.1), ({p.1, p.2} : Finset ι) ∈ E := by
        intro ⟨u, v⟩ hp
        obtain ⟨huv, hne⟩ := Finset.mem_filter.mp hp
        obtain ⟨huV, hvV⟩ := Finset.mem_product.mp huv
        have hne_uv : u ≠ v := fun h ↦ hne (by rw [h])
        have heK : ({u, v} : Finset ι) ∈ completeSimplex V :=
          mem_completeSimplex.mpr ⟨Finset.insert_nonempty _ _,
            Finset.insert_subset huV (Finset.singleton_subset_iff.mpr hvV)⟩
        refine Finset.mem_filter.mpr ⟨mem_facesOfDim.mpr ⟨heK, Finset.card_pair hne_uv⟩,
          u, by simp, v, by simp, ?_⟩
        rw [coboundary0_apply f hne_uv heK]
        change f u * (f v)⁻¹ ≠ 1
        intro h1
        exact hne (mul_inv_eq_one.mp h1).symm
      have hfib : ∀ e ∈ E,
          (((V ×ˢ V).filter (fun p : ι × ι ↦ f p.2 ≠ f p.1)).filter
            (fun p ↦ ({p.1, p.2} : Finset ι) = e)).card = 2 := by
        intro e he
        obtain ⟨h1, a, ha, b, hb, hne⟩ := Finset.mem_filter.mp he
        obtain ⟨hK, hc⟩ := mem_facesOfDim.mp h1
        have hab : a ≠ b := by
          intro h; subst h; exact hne (by simp [Cochain1.trivial])
        have he_eq : e = {a, b} := by
          symm
          exact Finset.eq_of_subset_of_card_le
            (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb))
            (by rw [Finset.card_pair hab, hc])
        have hfab : f b ≠ f a := by
          intro hfeq
          apply hne
          rw [coboundary0_apply f hab (he_eq ▸ hK), hfeq, mul_inv_cancel]
          rfl
        have hset :
            ((V ×ˢ V).filter (fun p : ι × ι ↦ f p.2 ≠ f p.1)).filter
              (fun p ↦ ({p.1, p.2} : Finset ι) = e) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, he_eq]
          constructor
          · rintro ⟨⟨_, hfxy⟩, hpair⟩
            have hx : x ∈ ({a, b} : Finset ι) := hpair ▸ by simp
            have hy : y ∈ ({a, b} : Finset ι) := hpair ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact (hfxy rfl).elim
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact (hfxy rfl).elim
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨(mem_completeSimplex.mp hK).2 ha, (mem_completeSimplex.mp hK).2 hb⟩,
                hfab⟩, rfl⟩
            · exact ⟨⟨⟨(mem_completeSimplex.mp hK).2 hb, (mem_completeSimplex.mp hK).2 ha⟩,
                hfab.symm⟩, Finset.pair_comm _ _⟩
        rw [hset, Finset.card_pair (by intro h; exact hab (Prod.mk.inj h).1)]
      rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.sum_congr rfl hfib,
        Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hchoose2 : (2 : ℝ) * (Nat.choose (d + 1) 2 : ℝ) = ((d + 1 : ℕ) : ℝ) * (d : ℝ) := by
    have hnat : 2 * Nat.choose (d + 1) 2 = (d + 1) * d := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (d + 1)).two_dvd
    exact_mod_cast hnat
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by linarith
  have hc2_pos : (0 : ℝ) < (Nat.choose (d + 1) 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hdoubleR :
      (d + 1 : ℝ) * ((V.filter (fun v ↦ f v ≠ f u₀)).card : ℝ) ≤ 2 * (E.card : ℝ) := by
    exact_mod_cast hdouble
  refine hdist_le.trans ?_
  rw [hdist_val, hnorm_val, div_le_div_iff₀ hd1_pos hc2_pos]
  have h2c : (2 : ℝ) * (Nat.choose (d + 1) 2 : ℝ) = (d + 1 : ℝ) * (d : ℝ) := by
    push_cast at hchoose2; exact hchoose2
  have hmul_d : ((V.filter (fun v ↦ f v ≠ f u₀)).card : ℝ) * ((d + 1 : ℝ) * (d : ℝ)) ≤
      2 * (E.card : ℝ) * (d : ℝ) := by nlinarith
  have hE_le : 2 * (E.card : ℝ) * (d : ℝ) ≤ 2 * (E.card : ℝ) * (d + 1 : ℝ) := by
    have hE_nn : (0 : ℝ) ≤ (E.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  nlinarith

/-- Every complete `d`-simplex (`d ≥ 2`) `1`-expands in dimension `1` over any group `G`. -/
theorem completeSimplex_expands1_one {V : Finset ι} {d : ℕ} (hV : V.card = d + 1) (hd : 2 ≤ d)
    {G : Type*} [Group G] :
    Expands1 (completeSimplex V) (finite_faces_completeSimplex V) d G 1 := by
  classical
  intro F
  rw [one_mul]
  let K := completeSimplex V
  let hfin := finite_faces_completeSimplex V
  let ψ : ι → ι → G := fun v u ↦ F u v
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v₀, _, hmin⟩ :=
    V.exists_min_image (fun v ↦ (cochain1DiffSet K hfin F (coboundary0 K (ψ v))).card) hVne
  have hdist_le :
      cochain1DistToCoboundary K hfin d F ≤ cochain1Dist K hfin d F (coboundary0 K (ψ v₀)) :=
    csInf_le (bddBelow_cochain1Dist K hfin d F) ⟨ψ v₀, rfl⟩
  set D0 := cochain1DiffSet K hfin F (coboundary0 K (ψ v₀))
  set T := coboundary1Support K hfin F
  have hdist_val :
      cochain1Dist K hfin d F (coboundary0 K (ψ v₀)) =
        (D0.card : ℝ) / (Nat.choose (d + 1) 2 : ℝ) := by
    unfold cochain1Dist
    exact completeSimplex_faceSetNorm_eq (k := 1) hV fun e he ↦ by
      obtain ⟨h1, _⟩ := Finset.mem_filter.mp he
      obtain ⟨hK, hc⟩ := mem_facesOfDim.mp h1
      exact ⟨(mem_completeSimplex.mp hK).2, hc⟩
  have hnorm_val :
      coboundary1Norm K hfin d F = (T.card : ℝ) / (Nat.choose (d + 1) 3 : ℝ) := by
    unfold coboundary1Norm
    exact completeSimplex_faceSetNorm_eq (k := 2) hV fun t ht ↦ by
      obtain ⟨h1, _⟩ := Finset.mem_filter.mp ht
      obtain ⟨hK, hc⟩ := mem_facesOfDim.mp h1
      exact ⟨(mem_completeSimplex.mp hK).2, hc⟩
  have hdiff_eq : ∀ v ∈ V,
      (cochain1DiffSet K hfin F (coboundary0 K (ψ v))).card =
        (T.filter (fun t ↦ v ∈ t)).card := by
    intro v hvV
    refine Finset.card_bij (fun e _ ↦ insert v e) ?_ ?_ ?_
    · intro e he
      obtain ⟨he1, x, hx, y, hy, hne⟩ := Finset.mem_filter.mp he
      obtain ⟨heK, hec⟩ := mem_facesOfDim.mp he1
      have hxy : x ≠ y := by
        intro h; subst h; exact hne (by simp)
      have he_eq : e = {x, y} := by
        symm
        exact Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
          (by rw [Finset.card_pair hxy, hec])
      have hv_not : v ∉ e := by
        intro hve
        rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hve
        rcases hve with rfl | rfl
        · rw [coboundary0_apply (ψ v) hxy (he_eq ▸ heK)] at hne
          apply hne
          dsimp only [ψ]
          rw [Cochain1.apply_self, one_mul, F.symm y v]
        · rw [coboundary0_apply (ψ v) hxy (he_eq ▸ heK)] at hne
          apply hne
          dsimp only [ψ]
          rw [Cochain1.apply_self, inv_one, mul_one]
      have hxv : x ≠ v := fun h ↦ hv_not (h ▸ hx)
      have hyv : y ≠ v := fun h ↦ hv_not (h ▸ hy)
      have htK : insert v e ∈ K := mem_completeSimplex.mpr
        ⟨Finset.insert_nonempty _ _, Finset.insert_subset hvV (mem_completeSimplex.mp heK).2⟩
      have htc : (insert v e).card = 3 := by
        rw [Finset.card_insert_of_notMem hv_not, hec]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_facesOfDim.mpr ⟨htK, htc⟩, ?_⟩,
        Finset.mem_insert_self v e⟩
      intro htriv
      have h1 := htriv x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
        v (Finset.mem_insert_self v e) hxy hyv hxv
      unfold coboundary1 at h1
      rw [coboundary0_apply (ψ v) hxy (he_eq ▸ heK)] at hne
      apply hne
      dsimp only [ψ]
      have hmul : F x y * (F y v * F v x) = 1 := by simpa [mul_assoc] using h1
      rw [eq_inv_of_mul_eq_one_left hmul, mul_inv_rev, F.symm v x]
    · intro e₁ he₁ e₂ he₂ heq
      have hv_not : ∀ e ∈ cochain1DiffSet K hfin F (coboundary0 K (ψ v)), v ∉ e := by
        intro e he hve
        obtain ⟨he1, x, hx, y, hy, hne⟩ := Finset.mem_filter.mp he
        obtain ⟨heK, hec⟩ := mem_facesOfDim.mp he1
        have hxy : x ≠ y := by intro h; subst h; exact hne (by simp)
        have he_eq : e = {x, y} := by
          symm
          exact Finset.eq_of_subset_of_card_le
            (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
            (by rw [Finset.card_pair hxy, hec])
        rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hve
        rw [coboundary0_apply (ψ v) hxy (he_eq ▸ heK)] at hne
        rcases hve with rfl | rfl
        · apply hne; dsimp only [ψ]; rw [Cochain1.apply_self, one_mul, F.symm y v]
        · apply hne; dsimp only [ψ]; rw [Cochain1.apply_self, inv_one, mul_one]
      have := congrArg (fun s ↦ s.erase v) heq
      simpa [Finset.erase_insert (hv_not e₁ he₁), Finset.erase_insert (hv_not e₂ he₂)] using this
    · intro t ht
      obtain ⟨htT, hvt⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht2, hnot⟩ := Finset.mem_filter.mp htT
      obtain ⟨htK, htc⟩ := mem_facesOfDim.mp ht2
      have hec : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvt, htc]
      obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hec
      have hx_er : x ∈ t.erase v := heq ▸ by simp
      have hy_er : y ∈ t.erase v := heq ▸ by simp
      obtain ⟨hxv, hxt⟩ := Finset.mem_erase.mp hx_er
      obtain ⟨hyv, hyt⟩ := Finset.mem_erase.mp hy_er
      have heK : t.erase v ∈ K := (K.isRelLowerSet_faces htK).2 (Finset.erase_subset v t)
        (Finset.card_pos.mp (by omega))
      refine ⟨t.erase v, Finset.mem_filter.mpr ⟨mem_facesOfDim.mpr ⟨heK, hec⟩,
        x, hx_er, y, hy_er, ?_⟩, Finset.insert_erase hvt⟩
      intro heqF
      apply hnot
      have htriv_xyv : coboundary1 F x y v = 1 := by
        rw [coboundary0_apply (ψ v) hxy (heq ▸ heK)] at heqF
        unfold coboundary1
        rw [heqF]
        dsimp only [ψ]
        rw [F.symm v x]
        group
      intro a ha b hb c hc hab hbc hac
      have hteq : t = {v, x, y} := by rw [← Finset.insert_erase hvt, heq]
      rw [hteq] at ha hb hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      unfold coboundary1 at htriv_xyv ⊢
      have hcyc : F y v * F v x * F x y = 1 := by
        have h1 := congrArg (fun g ↦ (F x y)⁻¹ * g * F x y) htriv_xyv
        simpa [mul_assoc] using h1
      have hcyc2 : F v x * F x y * F y v = 1 := by
        have h1 := congrArg (fun g ↦ (F y v)⁻¹ * g * F y v) hcyc
        simpa [mul_assoc] using h1
      have hrev : F y x * F x v * F v y = 1 := by
        have h1 := congrArg (fun g ↦ g⁻¹) htriv_xyv
        simp only [mul_inv_rev, inv_one] at h1
        rw [← F.symm v x, ← F.symm y v, ← F.symm x y] at h1
        have h2 := congrArg (fun g ↦ (F x v)⁻¹ * g * F x v) (by simpa [mul_assoc] using h1)
        have h3 := congrArg (fun g ↦ (F v y)⁻¹ * g * F v y) (by simpa [mul_assoc] using h2)
        simpa [mul_assoc] using h3
      have hrev2 : F x v * F v y * F y x = 1 := by
        have h1 := congrArg (fun g ↦ (F y x)⁻¹ * g * F y x) hrev
        simpa [mul_assoc] using h1
      have hrev3 : F v y * F y x * F x v = 1 := by
        have h1 := congrArg (fun g ↦ (F x v)⁻¹ * g * F x v) hrev2
        simpa [mul_assoc] using h1
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;>
        first
        | exact (hab rfl).elim
        | exact (hbc rfl).elim
        | exact (hac rfl).elim
        | exact htriv_xyv
        | exact hcyc
        | exact hcyc2
        | exact hrev
        | exact hrev2
        | exact hrev3
  have hsum : (d + 1) * D0.card ≤ 3 * T.card := by
    have h1 : (d + 1) * D0.card ≤
        ∑ v ∈ V, (cochain1DiffSet K hfin F (coboundary0 K (ψ v))).card := by
      rw [← hV, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hmin
    have h2 : ∑ v ∈ V, (T.filter (fun t ↦ v ∈ t)).card = 3 * T.card := by
      have hrew : ∀ v ∈ V, (T.filter (fun t ↦ v ∈ t)).card =
          ∑ t ∈ T, if v ∈ t then 1 else 0 := fun v _ ↦ Finset.card_filter _ _
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      have hinner : ∀ t ∈ T, (∑ v ∈ V, if v ∈ t then 1 else 0) = 3 := by
        intro t ht
        rw [← Finset.card_filter]
        obtain ⟨htK, htc⟩ := mem_facesOfDim.mp (Finset.mem_filter.mp ht).1
        have hsub : t ⊆ V := (mem_completeSimplex.mp htK).2
        have heq : V.filter (fun v ↦ v ∈ t) = t := by
          ext v; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
        rw [heq, htc]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hdiff_eq, h2] at h1
    exact h1
  have hchoose3 :
      3 * Nat.choose (d + 1) 3 = (d - 1) * Nat.choose (d + 1) 2 := by
    have := Nat.choose_succ_right_eq (d + 1) 2
    have hsub : d + 1 - 2 = d - 1 := by omega
    rw [hsub] at this
    linarith
  have hchoose3R : (3 : ℝ) * (Nat.choose (d + 1) 3 : ℝ) =
      ((d - 1 : ℕ) : ℝ) * (Nat.choose (d + 1) 2 : ℝ) := by exact_mod_cast hchoose3
  have hc2_pos : (0 : ℝ) < (Nat.choose (d + 1) 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc3_pos : (0 : ℝ) < (Nat.choose (d + 1) 3 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsumR : ((d + 1 : ℕ) : ℝ) * (D0.card : ℝ) ≤ 3 * (T.card : ℝ) := by exact_mod_cast hsum
  have hdm1_le : ((d - 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show d - 1 ≤ d + 1 by omega)
  refine hdist_le.trans ?_
  rw [hdist_val, hnorm_val, div_le_div_iff₀ hc2_pos hc3_pos]
  have hD0_nn : (0 : ℝ) ≤ (D0.card : ℝ) := Nat.cast_nonneg _
  have h1 : (3 : ℝ) * ((D0.card : ℝ) * (Nat.choose (d + 1) 3 : ℝ)) =
      (D0.card : ℝ) * ((d - 1 : ℕ) : ℝ) * (Nat.choose (d + 1) 2 : ℝ) := by
    calc (3 : ℝ) * ((D0.card : ℝ) * (Nat.choose (d + 1) 3 : ℝ))
        = (D0.card : ℝ) * ((3 : ℝ) * (Nat.choose (d + 1) 3 : ℝ)) := by ring
      _ = (D0.card : ℝ) * ((d - 1 : ℕ) : ℝ) * (Nat.choose (d + 1) 2 : ℝ) := by
            rw [hchoose3R]; ring
  have h2 : (D0.card : ℝ) * ((d - 1 : ℕ) : ℝ) * (Nat.choose (d + 1) 2 : ℝ) ≤
      (D0.card : ℝ) * ((d + 1 : ℕ) : ℝ) * (Nat.choose (d + 1) 2 : ℝ) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdm1_le hD0_nn) hc2_pos.le
  have h3 : (D0.card : ℝ) * ((d + 1 : ℕ) : ℝ) * (Nat.choose (d + 1) 2 : ℝ) ≤
      (3 : ℝ) * ((T.card : ℝ) * (Nat.choose (d + 1) 2 : ℝ)) := by
    have hsumR' : (D0.card : ℝ) * ((d + 1 : ℕ) : ℝ) ≤ (3 : ℝ) * (T.card : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_right hsumR' hc2_pos.le
    linarith
  linarith

/-- Every complete `d`-simplex is a `1`-coboundary expander over any group `G`. -/
theorem completeSimplex_isCoboundaryExpander_one {V : Finset ι} {d : ℕ} (hV : V.card = d + 1)
    {G : Type*} [Group G] :
    IsCoboundaryExpander (completeSimplex V) (finite_faces_completeSimplex V) d G 1 := by
  intro σ hσ hle
  have hσV : σ ⊆ V := by
    rcases hσ with rfl | hmem
    · exact Finset.empty_subset V
    · exact (mem_completeSimplex.mp hmem).2
  have hcard : (V \ σ).card = (d - σ.card) + 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hσV, hV]
    omega
  have hlink : link (completeSimplex V) σ = completeSimplex (V \ σ) :=
    link_completeSimplex hσV
  constructor
  · have h0 := completeSimplex_expands0_one (G := G) hcard (by omega)
    simpa only [hlink] using h0
  · have h1 := completeSimplex_expands1_one (G := G) hcard (by omega)
    simpa only [hlink] using h1

end Expansion

end CslibFrontier.SimplicialComplex
