module

public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
public import CslibFrontier.Logics.Propositional.CNF.Parity
public import CslibFrontier.Logics.Propositional.ParitySystem
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bipartite Boundary Expanders, Weak Expanders, Closures, and Resolution Width

Formalizes finite bipartite boundary expanders (`IsBoundaryExpander`) and weak boundary expanders
(`IsWeakExpander`) on top of `Cslib.Bipartite`, together with `(r, J)`-contained sets, unique
maximal closures (`closure`), extensions (`extension`), right-vertex deletion (`deleteRight`),
preservation of weak boundary expansion under deleting an extension, step-by-step closure
composition, extension cardinality bounds, and a resolution width lower bound for unsatisfiable
weakly expanding linear systems over `𝔽₂`.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics.Expander

open Cslib Cslib.Bipartite Cslib.Logic.PL Finset

section BipartiteGraphs

variable {L R : Type*}

/-- A finite bipartite graph with left vertex set `L`, right vertex set `R`, and edge set
`edges ⊆ L × R`. -/
@[ext]
structure BipartiteRel (L R : Type*) where
  /-- Set of left-to-right edges. -/
  edges : Set (L × R)

/-- Left-to-right adjacency relation of a bipartite graph. -/
@[expose] def BipartiteRel.adj (G : BipartiteRel L R) (i : L) (v : R) : Prop :=
  (i, v) ∈ G.edges

section BasicOps

variable [Fintype R]

/-- The neighbours `N_G(I)` of a left vertex set `I`. -/
noncomputable def BipartiteRel.neighbors (G : BipartiteRel L R) (I : Finset L) : Finset R := by
  classical exact Cslib.Bipartite.neighbors G.adj I

/-- The unique neighbours (boundary) `∂_G(I)` of a left vertex set `I`. -/
noncomputable def BipartiteRel.boundary (G : BipartiteRel L R) (I : Finset L) : Finset R := by
  classical exact Cslib.Bipartite.uniqueNeighbors G.adj I

/-- Membership in `G.neighbors I`. -/
theorem BipartiteRel.mem_neighbors {G : BipartiteRel L R} {I : Finset L} {v : R} :
    v ∈ G.neighbors I ↔ ∃ i ∈ I, G.adj i v := by
  classical
  simp [BipartiteRel.neighbors, Cslib.Bipartite.mem_neighbors]

/-- Membership in `G.boundary I`: `v` is adjacent to a unique `i ∈ I`. -/
theorem BipartiteRel.mem_boundary {G : BipartiteRel L R} {I : Finset L} {v : R} :
    v ∈ G.boundary I ↔ ∃! i, i ∈ I ∧ G.adj i v := by
  classical
  simp only [BipartiteRel.boundary, Cslib.Bipartite.mem_uniqueNeighbors, Finset.card_eq_one,
    Finset.ext_iff, Finset.mem_bipartiteBelow, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, (hi i).2 rfl, fun j hj => (hi j).1 hj⟩
  · rintro ⟨i, hi, huniq⟩
    exact ⟨i, fun j => ⟨huniq j, fun h => h ▸ hi⟩⟩

/-- Boundary is a subset of neighbours. -/
theorem BipartiteRel.boundary_subset_neighbors (G : BipartiteRel L R) (I : Finset L) :
    G.boundary I ⊆ G.neighbors I := by
  classical exact Cslib.Bipartite.uniqueNeighbors_subset_neighbors (G := G.adj) I

/-- Neighbours are monotone. -/
theorem BipartiteRel.neighbors_mono (G : BipartiteRel L R) {I₁ I₂ : Finset L} (h : I₁ ⊆ I₂) :
    G.neighbors I₁ ⊆ G.neighbors I₂ := by
  intro v hv
  obtain ⟨i, hi, hadj⟩ := G.mem_neighbors.1 hv
  exact G.mem_neighbors.2 ⟨i, h hi, hadj⟩

/-- Neighbours of a union equal the union of neighbours. -/
theorem BipartiteRel.neighbors_union [DecidableEq L] [DecidableEq R] (G : BipartiteRel L R)
    (I₁ I₂ : Finset L) : G.neighbors (I₁ ∪ I₂) = G.neighbors I₁ ∪ G.neighbors I₂ := by
  ext v
  simp only [BipartiteRel.mem_neighbors, Finset.mem_union]
  constructor
  · rintro ⟨i, hi | hi, hadj⟩
    · exact Or.inl ⟨i, hi, hadj⟩
    · exact Or.inr ⟨i, hi, hadj⟩
  · rintro (⟨i, hi, hadj⟩ | ⟨i, hi, hadj⟩)
    · exact ⟨i, Or.inl hi, hadj⟩
    · exact ⟨i, Or.inr hi, hadj⟩

/-- Boundary of a union is contained in the union of boundaries. -/
theorem BipartiteRel.boundary_union_subset [DecidableEq L] [DecidableEq R] (G : BipartiteRel L R)
    (I₁ I₂ : Finset L) : G.boundary (I₁ ∪ I₂) ⊆ G.boundary I₁ ∪ G.boundary I₂ := by
  intro v hv
  obtain ⟨i, ⟨hi, hadj⟩, huniq⟩ := G.mem_boundary.1 hv
  rcases Finset.mem_union.1 hi with hi₁ | hi₂
  · exact Finset.mem_union_left _ (G.mem_boundary.2
      ⟨i, ⟨hi₁, hadj⟩, fun j ⟨hj₁, hjadj⟩ => huniq j ⟨Finset.mem_union_left _ hj₁, hjadj⟩⟩)
  · exact Finset.mem_union_right _ (G.mem_boundary.2
      ⟨i, ⟨hi₂, hadj⟩, fun j ⟨hj₂, hjadj⟩ => huniq j ⟨Finset.mem_union_right _ hj₂, hjadj⟩⟩)

/-- Boundary of a singleton `{i}` equals its neighbours. -/
theorem BipartiteRel.boundary_singleton (G : BipartiteRel L R) (i : L) :
    G.boundary {i} = G.neighbors {i} := by
  ext v
  simp only [BipartiteRel.mem_boundary, BipartiteRel.mem_neighbors, Finset.mem_singleton]
  constructor
  · rintro ⟨j, ⟨rfl, hadj⟩, -⟩
    exact ⟨j, rfl, hadj⟩
  · rintro ⟨j, rfl, hadj⟩
    exact ⟨j, ⟨rfl, hadj⟩, fun _ ⟨h, _⟩ => h⟩

/-- Boundary of the empty set is empty. -/
@[simp] theorem BipartiteRel.boundary_empty (G : BipartiteRel L R) : G.boundary ∅ = ∅ := by
  ext v
  simp [BipartiteRel.mem_boundary]

/-- Neighbours of the empty set is empty. -/
@[simp] theorem BipartiteRel.neighbors_empty (G : BipartiteRel L R) : G.neighbors ∅ = ∅ := by
  ext v
  simp [BipartiteRel.mem_neighbors]

/-- Every left vertex has degree at most `Δ`. -/
@[expose] def BipartiteRel.IsLeftBounded (G : BipartiteRel L R) (Δ : ℕ) : Prop :=
  ∀ i : L, #(G.neighbors {i}) ≤ Δ

/-- Double-counting inequality relating neighbours, boundary, and left degree:
`2 * |N_G(I)| ≤ |∂_G(I)| + Δ * |I|`. -/
theorem BipartiteRel.two_mul_card_neighbors_le {G : BipartiteRel L R} {Δ : ℕ}
    (hG : G.IsLeftBounded Δ) (I : Finset L) :
    2 * #(G.neighbors I) ≤ #(G.boundary I) + Δ * #I := by
  classical
  have hLB : Cslib.Bipartite.IsLeftBounded G.adj Δ := by
    intro i
    have hi := hG i
    have heq : Finset.univ.bipartiteAbove G.adj i = G.neighbors {i} := by
      ext v
      simp [BipartiteRel.mem_neighbors, Finset.mem_bipartiteAbove]
    rwa [heq]
  simpa [BipartiteRel.neighbors, BipartiteRel.boundary] using
    Cslib.Bipartite.two_mul_card_neighbors_le (G := G.adj) hLB I

/-- An **`(r, Δ, c)`-boundary expander**: left degrees are at most `Δ`, and
every `I ⊆ L` with `|I| ≤ r` satisfies `|∂(I)| ≥ c |I|`. -/
@[expose] def BipartiteRel.IsBoundaryExpander (G : BipartiteRel L R) (r : ℝ) (Δ : ℕ) (c : ℝ) :
    Prop :=
  G.IsLeftBounded Δ ∧ ∀ I : Finset L, (#I : ℝ) ≤ r → c * (#I : ℝ) ≤ (#(G.boundary I) : ℝ)

/-- An **`(r, Δ, c)`-weak (boundary) expander**: left degrees are at most `Δ`,
every nonempty `I ⊆ L` with `|I| ≤ r / 2` has `|∂(I)| > 0`, and every `I ⊆ L` with
`r / 2 < |I| ≤ r` has `|∂(I)| ≥ c |I|`. -/
@[expose] def BipartiteRel.IsWeakExpander (G : BipartiteRel L R) (r : ℝ) (Δ : ℕ) (c : ℝ) : Prop :=
  G.IsLeftBounded Δ ∧
    (∀ I : Finset L, I.Nonempty → (#I : ℝ) ≤ r / 2 → 0 < #(G.boundary I)) ∧
    (∀ I : Finset L, r / 2 < (#I : ℝ) → (#I : ℝ) ≤ r → c * (#I : ℝ) ≤ (#(G.boundary I) : ℝ))

/-- Every `(r, Δ, c)`-boundary expander with `c > 0` is an `(r, Δ, c)`-weak expander. -/
theorem BipartiteRel.IsBoundaryExpander.isWeakExpander {G : BipartiteRel L R}
    {r c : ℝ} {Δ : ℕ} (hG : G.IsBoundaryExpander r Δ c) (hc : 0 < c) :
    G.IsWeakExpander r Δ c := by
  refine ⟨hG.1, ?_, fun I _ hIr => hG.2 I hIr⟩
  intro I hIne hIhalf
  have hIpos : (0 : ℝ) < (#I : ℝ) := Nat.cast_pos.2 hIne.card_pos
  have hIr : (#I : ℝ) ≤ r := by linarith
  have hbd : (0 : ℝ) < (#(G.boundary I) : ℝ) := lt_of_lt_of_le (mul_pos hc hIpos) (hG.2 I hIr)
  exact Nat.cast_pos.1 hbd

/-- A left subset `I ⊆ L` is **`(r, J)`-contained** if `|I| ≤ r` and
`∂_G(I) ⊆ J`. -/
@[expose] def BipartiteRel.IsContained (G : BipartiteRel L R) (r : ℝ) (J : Finset R) (I : Finset L)
  :
    Prop :=
  (#I : ℝ) ≤ r ∧ G.boundary I ⊆ J

/-- A **closure of `J`** is an `(r, J)`-contained set of maximal size. -/
@[expose] def BipartiteRel.IsClosure (G : BipartiteRel L R) (r : ℝ) (J : Finset R) (I : Finset L) :
    Prop :=
  G.IsContained r J I ∧ ∀ I' : Finset L, G.IsContained r J I' → #I' ≤ #I

/-- If `0 ≤ r` and `L` is finite, there exists a closure of any `J ⊆ R`. -/
theorem BipartiteRel.exists_isClosure [Finite L] (G : BipartiteRel L R) {r : ℝ} (hr : 0 ≤ r)
    (J : Finset R) : ∃ I : Finset L, G.IsClosure r J I := by
  classical
  have := Fintype.ofFinite L
  let S : Finset (Finset L) := Finset.univ.filter fun I => G.IsContained r J I
  have hSne : S.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    simp [BipartiteRel.IsContained, hr]⟩⟩
  obtain ⟨I, hIS, hmax⟩ := Finset.exists_max_image S Finset.card hSne
  exact ⟨I, (Finset.mem_filter.1 hIS).2, fun I' hI' =>
    hmax I' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hI'⟩)⟩

/-- Canonical choice of closure `Cl_G(J)` (returning `∅` if `r < 0`, otherwise a closure of `J`).
When `|J| ≤ c * r / 2` in a weak or boundary expander, the closure is unique and coincides with
`G.closure r J`. -/
@[expose] noncomputable def BipartiteRel.closure [Finite L] (G : BipartiteRel L R) (r : ℝ)
    (J : Finset R) : Finset L := by
  classical
  exact if hr : 0 ≤ r then (G.exists_isClosure hr J).choose else ∅

/-- When `0 ≤ r`, `G.closure r J` is a closure of `J`. -/
theorem BipartiteRel.isClosure_closure [Finite L] (G : BipartiteRel L R) {r : ℝ} (hr : 0 ≤ r)
    (J : Finset R) : G.IsClosure r J (G.closure r J) := by
  classical
  simp only [BipartiteRel.closure, hr, ↓reduceDIte]
  exact (G.exists_isClosure hr J).choose_spec

/-- The **extension** of `J ⊆ R`: `Ext_G(J) := J ∪ N_G(Cl_G(J))`. -/
@[expose] noncomputable def BipartiteRel.extension [Finite L] [DecidableEq R] (G : BipartiteRel L R)
    (r : ℝ) (J : Finset R) : Finset R :=
  J ∪ G.neighbors (G.closure r J)

/-- `J ⊆ Ext_G(J)`. -/
theorem BipartiteRel.subset_extension [Finite L] [DecidableEq R] (G : BipartiteRel L R) (r : ℝ)
    (J : Finset R) : J ⊆ G.extension r J := Finset.subset_union_left

/-- `N_G(Cl_G(J)) ⊆ Ext_G(J)`. -/
theorem BipartiteRel.neighbors_closure_subset_extension [Finite L] [DecidableEq R]
    (G : BipartiteRel L R) (r : ℝ) (J : Finset R) :
    G.neighbors (G.closure r J) ⊆ G.extension r J := Finset.subset_union_right

/-! ### Closure properties in boundary and weak expanders -/

/-- In an `(r, Δ, c)`-boundary
expander with `c > 0`, any `(r, J)`-contained set (hence any closure of `J`) has size at most
`|J| / c`. -/
theorem BipartiteRel.IsBoundaryExpander.card_le_of_isContained {G : BipartiteRel L R}
    {r c : ℝ} {Δ : ℕ} (hG : G.IsBoundaryExpander r Δ c) (hc : 0 < c)
    {J : Finset R} {I : Finset L} (hI : G.IsContained r J I) :
    (#I : ℝ) ≤ (#J : ℝ) / c := by
  rw [le_div_iff₀ hc, mul_comm]
  have h1 : c * (#I : ℝ) ≤ (#(G.boundary I) : ℝ) := hG.2 I hI.1
  have h2 : (#(G.boundary I) : ℝ) ≤ (#J : ℝ) := Nat.cast_le.2 (Finset.card_le_card hI.2)
  exact h1.trans h2

/-- in an `(r, Δ, c)`-weak
expander with `c > 0`, every `(r, J)`-contained set (in particular any closure of `J`) has size
at most `max (|J| / c) (r / 2)`. -/
theorem BipartiteRel.IsWeakExpander.card_le_of_isContained {G : BipartiteRel L R}
    {r c : ℝ} {Δ : ℕ} (hG : G.IsWeakExpander r Δ c) (hc : 0 < c)
    {J : Finset R} {I : Finset L} (hI : G.IsContained r J I) :
    (#I : ℝ) ≤ max ((#J : ℝ) / c) (r / 2) := by
  by_cases hhalf : (#I : ℝ) ≤ r / 2
  · exact le_max_of_le_right hhalf
  · push Not at hhalf
    refine le_max_of_le_left ?_
    rw [le_div_iff₀ hc, mul_comm]
    have h1 : c * (#I : ℝ) ≤ (#(G.boundary I) : ℝ) := hG.2.2 I hhalf hI.1
    have h2 : (#(G.boundary I) : ℝ) ≤ (#J : ℝ) := Nat.cast_le.2 (Finset.card_le_card hI.2)
    exact h1.trans h2

/-- In an `(r, Δ, c)`-weak expander with `c > 0` and `|J| ≤ c * r / 2`, every `(r, J)`-contained
set has size at most `r / 2`. -/
theorem BipartiteRel.IsWeakExpander.card_le_half_of_isContained {G : BipartiteRel L R}
    {r c : ℝ} {Δ : ℕ} (hG : G.IsWeakExpander r Δ c) (hc : 0 < c)
    {J : Finset R} (hJ : (#J : ℝ) ≤ c * r / 2) {I : Finset L} (hI : G.IsContained r J I) :
    (#I : ℝ) ≤ r / 2 := by
  have h1 := hG.card_le_of_isContained hc hI
  have h2 : (#J : ℝ) / c ≤ r / 2 := by
    rw [div_le_iff₀ hc]
    linarith
  exact h1.trans (max_le h2 le_rfl)

/-- In an `(r, Δ, c)`-weak expander with `c > 0` and `|J| ≤ c * r / 2`, every `(r, J)`-contained
set is a subset of every closure of `J`. -/
theorem BipartiteRel.IsWeakExpander.subset_of_isContained_of_isClosure {G : BipartiteRel L R}
    {r c : ℝ} {Δ : ℕ} (hG : G.IsWeakExpander r Δ c) (hc : 0 < c)
    {J : Finset R} (hJ : (#J : ℝ) ≤ c * r / 2) {I₁ I₂ : Finset L}
    (hI₁ : G.IsContained r J I₁) (hI₂ : G.IsClosure r J I₂) : I₁ ⊆ I₂ := by
  classical
  have h1 : (#I₁ : ℝ) ≤ r / 2 := hG.card_le_half_of_isContained hc hJ hI₁
  have h2 : (#I₂ : ℝ) ≤ r / 2 := hG.card_le_half_of_isContained hc hJ hI₂.1
  have hu_card : (#(I₁ ∪ I₂) : ℝ) ≤ r := by
    have : (#(I₁ ∪ I₂) : ℝ) ≤ (#I₁ : ℝ) + (#I₂ : ℝ) := by
      exact_mod_cast Finset.card_union_le I₁ I₂
    linarith
  have hu_bd : G.boundary (I₁ ∪ I₂) ⊆ J :=
    (G.boundary_union_subset I₁ I₂).trans (Finset.union_subset hI₁.2 hI₂.1.2)
  have hle : #(I₁ ∪ I₂) ≤ #I₂ := hI₂.2 (I₁ ∪ I₂) ⟨hu_card, hu_bd⟩
  have heq : I₂ = I₁ ∪ I₂ := Finset.eq_of_subset_of_card_le Finset.subset_union_right hle
  exact heq.symm ▸ Finset.subset_union_left

/-- in an `(r, Δ, c)`-weak
expander with `c > 0`, if `|J| ≤ c * r / 2`, then the closure of `J` is unique. -/
theorem BipartiteRel.IsWeakExpander.closure_unique {G : BipartiteRel L R}
    {r c : ℝ} {Δ : ℕ} (hG : G.IsWeakExpander r Δ c) (hc : 0 < c)
    {J : Finset R} (hJ : (#J : ℝ) ≤ c * r / 2) {I₁ I₂ : Finset L}
    (hI₁ : G.IsClosure r J I₁) (hI₂ : G.IsClosure r J I₂) : I₁ = I₂ :=
  Finset.Subset.antisymm
    (hG.subset_of_isContained_of_isClosure hc hJ hI₁.1 hI₂)
    (hG.subset_of_isContained_of_isClosure hc hJ hI₂.1 hI₁)

/-- in an `(r, Δ, c)`-weak
expander with `c > 0` and `0 ≤ r`, if `|J| ≤ c * r / 2` and `J' ⊆ J`, then
`Cl_G(J') ⊆ Cl_G(J)`. -/
theorem BipartiteRel.IsWeakExpander.closure_mono [Finite L] {G : BipartiteRel L R}
    {r c : ℝ} {Δ : ℕ} (hG : G.IsWeakExpander r Δ c) (hc : 0 < c) (hr : 0 ≤ r)
    {J J' : Finset R} (hJ : (#J : ℝ) ≤ c * r / 2) (hJ'J : J' ⊆ J) :
    G.closure r J' ⊆ G.closure r J := by
  have hcl' := G.isClosure_closure hr J'
  have hcl := G.isClosure_closure hr J
  exact hG.subset_of_isContained_of_isClosure hc hJ ⟨hcl'.1.1, hcl'.1.2.trans hJ'J⟩ hcl

/-- uniqueness of closure in a
boundary expander. -/
theorem BipartiteRel.IsBoundaryExpander.closure_unique {G : BipartiteRel L R}
    {r c : ℝ} {Δ : ℕ} (hG : G.IsBoundaryExpander r Δ c) (hc : 0 < c)
    {J : Finset R} (hJ : (#J : ℝ) ≤ c * r / 2) {I₁ I₂ : Finset L}
    (hI₁ : G.IsClosure r J I₁) (hI₂ : G.IsClosure r J I₂) : I₁ = I₂ :=
  (hG.isWeakExpander hc).closure_unique hc hJ hI₁ hI₂

/-- monotonicity of closure in a
boundary expander. -/
theorem BipartiteRel.IsBoundaryExpander.closure_mono [Finite L] {G : BipartiteRel L R}
    {r c : ℝ} {Δ : ℕ} (hG : G.IsBoundaryExpander r Δ c) (hc : 0 < c) (hr : 0 ≤ r)
    {J J' : Finset R} (hJ : (#J : ℝ) ≤ c * r / 2) (hJ'J : J' ⊆ J) :
    G.closure r J' ⊆ G.closure r J :=
  (hG.isWeakExpander hc).closure_mono hc hr hJ hJ'J

/-- in an `(r, Δ, c)`-weak
expander, if `|Ext_G(J)| ≤ c * r / 2`, then `Cl_G(Ext_G(J)) = Cl_G(J)`. -/
theorem BipartiteRel.IsWeakExpander.closure_extension_eq [Finite L] [DecidableEq R]
    {G : BipartiteRel L R} {r c : ℝ} {Δ : ℕ} (hG : G.IsWeakExpander r Δ c) (hc : 0 < c)
    (hr : 0 ≤ r) {J : Finset R} (hExt : (#(G.extension r J) : ℝ) ≤ c * r / 2) :
    G.closure r (G.extension r J) = G.closure r J := by
  have hsub1 : G.closure r J ⊆ G.closure r (G.extension r J) :=
    hG.closure_mono hc hr hExt (G.subset_extension r J)
  have hJ : (#J : ℝ) ≤ c * r / 2 :=
    (Nat.cast_le.2 (Finset.card_le_card (G.subset_extension r J))).trans hExt
  have hclExt := G.isClosure_closure hr (G.extension r J)
  have hclJ := G.isClosure_closure hr J
  have hbd : G.boundary (G.closure r (G.extension r J)) ⊆ J := by
    intro v hv
    have hvExt : v ∈ G.extension r J := hclExt.1.2 hv
    rcases Finset.mem_union.1 hvExt with hvJ | hvN
    · exact hvJ
    · by_contra hvnotJ
      obtain ⟨i₁, hi₁, hadj₁⟩ := G.mem_neighbors.1 hvN
      have hvnotbd : v ∉ G.boundary (G.closure r J) := fun h => hvnotJ (hclJ.1.2 h)
      have hex₂ : ∃ i₂ ∈ G.closure r J, i₂ ≠ i₁ ∧ G.adj i₂ v := by
        by_contra! hno
        apply hvnotbd
        exact G.mem_boundary.2 ⟨i₁, ⟨hi₁, hadj₁⟩, fun j ⟨hj, hjadj⟩ => by
          by_contra hne; exact hno j hj hne hjadj⟩
      obtain ⟨i₂, hi₂, hne, hadj₂⟩ := hex₂
      obtain ⟨u, -, huniq⟩ := G.mem_boundary.1 hv
      have e₁ : i₁ = u := huniq i₁ ⟨hsub1 hi₁, hadj₁⟩
      have e₂ : i₂ = u := huniq i₂ ⟨hsub1 hi₂, hadj₂⟩
      exact hne (e₂.trans e₁.symm)
  exact Finset.Subset.antisymm
    (hG.subset_of_isContained_of_isClosure hc hJ ⟨hclExt.1.1, hbd⟩ hclJ) hsub1

/-! ### Vertex deletion `G \ J`, weak expansion preservation, and step-by-step closure -/

/-- The remaining left vertices after deleting `J ⊆ R`: those `i ∈ L` having
at least one neighbour outside `J`. -/
@[expose] noncomputable def BipartiteRel.leftRemaining [Fintype L] (G : BipartiteRel L R)
    (J : Finset R) : Finset L := by
  classical exact Finset.univ.filter fun i => ¬ G.neighbors {i} ⊆ J

/-- Membership in `G.leftRemaining J`. -/
theorem BipartiteRel.mem_leftRemaining [Fintype L] {G : BipartiteRel L R} {J : Finset R} {i : L} :
    i ∈ G.leftRemaining J ↔ ¬ G.neighbors {i} ⊆ J := by
  classical
  simp [BipartiteRel.leftRemaining]

/-- The remaining right vertices `R \ J`. -/
@[expose] def BipartiteRel.rightRemaining [DecidableEq R] (J : Finset R) : Finset R :=
  Finset.univ \ J

/-- The induced bipartite graph `G \ J` on `(leftRemaining G J) ⊔ (rightRemaining J)`. -/
@[expose] def BipartiteRel.deleteRight [Fintype L] [DecidableEq R] (G : BipartiteRel L R)
    (J : Finset R) :
    BipartiteRel {i : L // i ∈ G.leftRemaining J} {v : R // v ∈ BipartiteRel.rightRemaining J} where
  edges := {p | G.adj p.1.1 p.2.1}

/-- in an `(r, Δ, c)`-weak expander with `1 ≤ r` and
`|Ext_G(J)| ≤ c * r / 2`, a left vertex `i ∈ L` has all its neighbours in `Ext_G(J)` iff
`i ∈ Cl_G(J)`. -/
theorem BipartiteRel.IsWeakExpander.neighbors_subset_extension_iff [Finite L] [DecidableEq R]
    {G : BipartiteRel L R} {r c : ℝ} {Δ : ℕ} (hG : G.IsWeakExpander r Δ c) (hc : 0 < c)
    (hr : 1 ≤ r) {J : Finset R} (hExt : (#(G.extension r J) : ℝ) ≤ c * r / 2) (i : L) :
    G.neighbors {i} ⊆ G.extension r J ↔ i ∈ G.closure r J := by
  have hr0 : 0 ≤ r := by linarith
  constructor
  · intro hsub
    have hcont : G.IsContained r (G.extension r J) {i} := by
      refine ⟨by simpa using hr, ?_⟩
      rw [G.boundary_singleton]
      exact hsub
    have hsubCl := hG.subset_of_isContained_of_isClosure hc hExt hcont
      (G.isClosure_closure hr0 (G.extension r J))
    rw [hG.closure_extension_eq hc hr0 hExt] at hsubCl
    exact hsubCl (Finset.mem_singleton_self i)
  · intro hi
    exact (G.neighbors_mono (Finset.singleton_subset_iff.2 hi)).trans
      (G.neighbors_closure_subset_extension r J)

/-- `leftRemaining G (Ext_G(J)) = univ \ Cl_G(J)`. -/
theorem BipartiteRel.IsWeakExpander.leftRemaining_extension [Fintype L] [DecidableEq L]
    [DecidableEq R] {G : BipartiteRel L R} {r c : ℝ} {Δ : ℕ} (hG : G.IsWeakExpander r Δ c)
    (hc : 0 < c) (hr : 1 ≤ r) {J : Finset R} (hExt : (#(G.extension r J) : ℝ) ≤ c * r / 2) :
    G.leftRemaining (G.extension r J) = Finset.univ \ G.closure r J := by
  classical
  ext i
  simp only [BipartiteRel.leftRemaining, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, hG.neighbors_subset_extension_iff hc hr hExt]

/-- Lift a subset `I` of left vertices of `G \ J` to `L`. -/
@[expose] def liftLeft [Fintype L] {G : BipartiteRel L R} {J : Finset R}
    (I : Finset {i : L // i ∈ G.leftRemaining J}) : Finset L :=
  I.map ⟨Subtype.val, Subtype.val_injective⟩

/-- Lift a subset `K` of right vertices of `G \ J` to `R`. -/
@[expose] def liftRight [DecidableEq R] {J : Finset R}
    (K : Finset {v : R // v ∈ BipartiteRel.rightRemaining J}) : Finset R :=
  K.map ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem card_liftLeft [Fintype L] {G : BipartiteRel L R} {J : Finset R}
    (I : Finset {i : L // i ∈ G.leftRemaining J}) : #(liftLeft I) = #I :=
  Finset.card_map _

@[simp] theorem card_liftRight [DecidableEq R] {J : Finset R}
    (K : Finset {v : R // v ∈ BipartiteRel.rightRemaining J}) : #(liftRight K) = #K :=
  Finset.card_map _

/-- Boundary in `G \ J` lifts to `G.boundary (liftLeft I) \ J`. -/
theorem liftRight_boundary_deleteRight [Fintype L] [DecidableEq R] (G : BipartiteRel L R)
    (J : Finset R) (I : Finset {i : L // i ∈ G.leftRemaining J}) :
    liftRight ((G.deleteRight J).boundary I) = G.boundary (liftLeft I) \ J := by
  ext v
  simp only [liftRight, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
    BipartiteRel.rightRemaining, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, hbd, rfl⟩
    obtain ⟨⟨i, hi⟩, ⟨hiI, hadj⟩, huniq⟩ := (G.deleteRight J).mem_boundary.1 hbd
    refine ⟨G.mem_boundary.2 ⟨i, ⟨Finset.mem_map.2 ⟨⟨i, hi⟩, hiI, rfl⟩, hadj⟩, ?_⟩, hw⟩
    rintro j ⟨hjL, hjadj⟩
    obtain ⟨⟨j', hj'⟩, hjI, rfl⟩ := Finset.mem_map.1 hjL
    exact congrArg Subtype.val (huniq ⟨j', hj'⟩ ⟨hjI, hjadj⟩)
  · rintro ⟨hbd, hvJ⟩
    obtain ⟨i, ⟨hiL, hadj⟩, huniq⟩ := G.mem_boundary.1 hbd
    obtain ⟨⟨i', hi'⟩, hiI, rfl⟩ := Finset.mem_map.1 hiL
    refine ⟨v, hvJ, (G.deleteRight J).mem_boundary.2 ⟨⟨i', hi'⟩, ⟨hiI, hadj⟩, ?_⟩, rfl⟩
    rintro ⟨j, hj⟩ ⟨hjI, hjadj⟩
    exact Subtype.ext (huniq j ⟨Finset.mem_map.2 ⟨⟨j, hj⟩, hjI, rfl⟩, hjadj⟩)

/-- Neighbours in `G \ J` lift to `G.neighbors (liftLeft I) \ J`. -/
theorem liftRight_neighbors_deleteRight [Fintype L] [DecidableEq R] (G : BipartiteRel L R)
    (J : Finset R) (I : Finset {i : L // i ∈ G.leftRemaining J}) :
    liftRight ((G.deleteRight J).neighbors I) = G.neighbors (liftLeft I) \ J := by
  ext v
  simp only [liftRight, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
    BipartiteRel.rightRemaining, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, hnb, rfl⟩
    obtain ⟨⟨i, hi⟩, hiI, hadj⟩ := (G.deleteRight J).mem_neighbors.1 hnb
    exact ⟨G.mem_neighbors.2 ⟨i, Finset.mem_map.2 ⟨⟨i, hi⟩, hiI, rfl⟩, hadj⟩, hw⟩
  · rintro ⟨hnb, hvJ⟩
    obtain ⟨i, hiL, hadj⟩ := G.mem_neighbors.1 hnb
    obtain ⟨⟨i', hi'⟩, hiI, rfl⟩ := Finset.mem_map.1 hiL
    exact ⟨v, hvJ, (G.deleteRight J).mem_neighbors.2 ⟨⟨i', hi'⟩, hiI, hadj⟩, rfl⟩

/-- Left degree bound is preserved by `deleteRight`. -/
theorem BipartiteRel.IsLeftBounded.deleteRight [Fintype L] [DecidableEq R]
    {G : BipartiteRel L R} {Δ : ℕ} (hG : G.IsLeftBounded Δ) (J : Finset R) :
    (G.deleteRight J).IsLeftBounded Δ := by
  intro i
  rw [← card_liftRight, liftRight_neighbors_deleteRight]
  have hsing : liftLeft ({i} : Finset {x : L // x ∈ G.leftRemaining J}) = {i.1} := by
    simp [liftLeft]
  rw [hsing]
  exact (Finset.card_le_card Finset.sdiff_subset).trans (hG i.1)

/-- if `G` is an
`(r, Δ, c)`-boundary expander (`c > 0`, `1 ≤ r`) and `|Ext_G(J)| ≤ c * r / 4`, then
`G \ Ext_G(J)` is an `(r, Δ, c / 2)`-weak expander. -/
theorem BipartiteRel.IsBoundaryExpander.isWeakExpander_deleteRight_extension [Fintype L]
    [DecidableEq R] {G : BipartiteRel L R} {r c : ℝ} {Δ : ℕ}
    (hG : G.IsBoundaryExpander r Δ c) (hc : 0 < c) (hr : 1 ≤ r) {J : Finset R}
    (hExt : (#(G.extension r J) : ℝ) ≤ c * r / 4) :
    (G.deleteRight (G.extension r J)).IsWeakExpander r Δ (c / 2) := by
  classical
  have hr0 : 0 ≤ r := by linarith
  have hExt2 : (#(G.extension r J) : ℝ) ≤ c * r / 2 := by linarith
  have hGw := hG.isWeakExpander hc
  refine ⟨hG.1.deleteRight _, ?_, ?_⟩
  · intro I hIne hIhalf
    by_contra hzero
    have hbdEmpty : (G.deleteRight (G.extension r J)).boundary I = ∅ :=
      Finset.card_eq_zero.1 (Nat.eq_zero_of_not_pos hzero)
    have hbdSub : G.boundary (liftLeft I) ⊆ G.extension r J := by
      have h := liftRight_boundary_deleteRight G (G.extension r J) I
      rw [hbdEmpty] at h
      simp only [liftRight, Finset.map_empty] at h
      exact Finset.sdiff_eq_empty_iff_subset.1 h.symm
    have hClcard : (#(G.closure r J) : ℝ) ≤ r / 2 := by
      have hJ : (#J : ℝ) ≤ c * r / 2 :=
        (Nat.cast_le.2 (Finset.card_le_card (G.subset_extension r J))).trans hExt2
      exact hGw.card_le_half_of_isContained hc hJ (G.isClosure_closure hr0 J).1
    have huCard : (#(liftLeft I ∪ G.closure r J) : ℝ) ≤ r := by
      have hle : (#(liftLeft I ∪ G.closure r J) : ℝ) ≤ (#I : ℝ) + (#(G.closure r J) : ℝ) := by
        rw [← card_liftLeft I]
        exact_mod_cast Finset.card_union_le (liftLeft I) (G.closure r J)
      linarith
    have huBd : G.boundary (liftLeft I ∪ G.closure r J) ⊆ G.extension r J :=
      (G.boundary_union_subset _ _).trans (Finset.union_subset hbdSub
        ((G.isClosure_closure hr0 J).1.2.trans (G.subset_extension r J)))
    have huSub : liftLeft I ∪ G.closure r J ⊆ G.closure r J := by
      have h := hGw.subset_of_isContained_of_isClosure hc hExt2 ⟨huCard, huBd⟩
        (G.isClosure_closure hr0 (G.extension r J))
      rwa [hGw.closure_extension_eq hc hr0 hExt2] at h
    obtain ⟨⟨i, hi⟩, hiI⟩ := hIne
    have hiCl : i ∈ G.closure r J :=
      huSub (Finset.mem_union_left _ (Finset.mem_map.2 ⟨⟨i, hi⟩, hiI, rfl⟩))
    have hrem := hGw.leftRemaining_extension hc hr hExt2
    rw [hrem, Finset.mem_sdiff] at hi
    exact hi.2 hiCl
  · intro I hIgt hIle
    have hbdEq := liftRight_boundary_deleteRight G (G.extension r J) I
    have hcard_ge :
        (#(G.boundary (liftLeft I)) : ℝ) - (#(G.extension r J) : ℝ) ≤
          (#((G.deleteRight (G.extension r J)).boundary I) : ℝ) := by
      rw [← card_liftRight, hbdEq]
      have h1 : #(G.boundary (liftLeft I)) ≤
          #(G.boundary (liftLeft I) \ G.extension r J) + #(G.extension r J) := by
        calc #(G.boundary (liftLeft I))
            ≤ #(G.boundary (liftLeft I) \ G.extension r J ∪ G.extension r J) :=
              Finset.card_le_card (fun x hx => by
                by_cases h : x ∈ G.extension r J
                · exact Finset.mem_union_right _ h
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, h⟩))
          _ ≤ _ := Finset.card_union_le _ _
      have h1r : (#(G.boundary (liftLeft I)) : ℝ) ≤
          (#(G.boundary (liftLeft I) \ G.extension r J) : ℝ) + (#(G.extension r J) : ℝ) := by
        exact_mod_cast h1
      linarith
    have hGbd : c * (#I : ℝ) ≤ (#(G.boundary (liftLeft I)) : ℝ) := by
      rw [← card_liftLeft I]
      exact hG.2 (liftLeft I) (by simpa using hIle)
    have hhalf : c * r / 4 ≤ (c / 2) * (#I : ℝ) := by nlinarith
    linarith

/-- if `G` is an `(r, Δ, c)`-
boundary expander (`c > 0`, `1 ≤ r`), `|Ext_G(J)| ≤ c * r / 4`, `G' = G \ Ext_G(J)`, and
`J' ⊆ R \ Ext_G(J)` satisfies `|Ext_G(J ∪ J')| ≤ c * r / 4`, then
`Cl_G(J ∪ J') = Cl_G(J) ∪ Cl_{G'}(J')` (lifted) and `Ext_G(J) ∪ Ext_{G'}(J') = Ext_G(J ∪ J')`. -/
theorem BipartiteRel.IsBoundaryExpander.closure_step_by_step [Fintype L] [DecidableEq L]
    [DecidableEq R] {G : BipartiteRel L R} {r c : ℝ} {Δ : ℕ} (hG : G.IsBoundaryExpander r Δ c)
    (hc : 0 < c) (hr : 1 ≤ r) {J : Finset R}
    (hExtJ : (#(G.extension r J) : ℝ) ≤ c * r / 4)
    (J' : Finset {v : R // v ∈ BipartiteRel.rightRemaining (G.extension r J)})
    (hExtJJ' : (#(G.extension r (J ∪ liftRight J')) : ℝ) ≤ c * r / 4) :
    let G' := G.deleteRight (G.extension r J)
    G.closure r (J ∪ liftRight J') = G.closure r J ∪ liftLeft (G'.closure r J') ∧
    G.extension r (J ∪ liftRight J') = G.extension r J ∪ liftRight (G'.extension r J') := by
  intro G'
  have hr0 : 0 ≤ r := by linarith
  have hGw := hG.isWeakExpander hc
  have hG'w : G'.IsWeakExpander r Δ (c / 2) :=
    hG.isWeakExpander_deleteRight_extension hc hr hExtJ
  have hExtJ2 : (#(G.extension r J) : ℝ) ≤ c * r / 2 := by linarith
  have hExtJJ'2 : (#(G.extension r (J ∪ liftRight J')) : ℝ) ≤ c * r / 2 := by linarith
  have hJJ' : (#(J ∪ liftRight J') : ℝ) ≤ c * r / 2 :=
    (Nat.cast_le.2 (Finset.card_le_card (G.subset_extension r _))).trans hExtJJ'2
  have hJ'card : (#J' : ℝ) ≤ (c / 2) * r / 2 := by
    have hsub : liftRight J' ⊆ G.extension r (J ∪ liftRight J') :=
      Finset.subset_union_right.trans (G.subset_extension r _)
    have hle : (#J' : ℝ) ≤ (#(G.extension r (J ∪ liftRight J')) : ℝ) := by
      rw [← card_liftRight J']
      exact_mod_cast Finset.card_le_card hsub
    linarith
  have hI_sub : G.closure r J ∪ liftLeft (G'.closure r J') ⊆ G.closure r (J ∪ liftRight J') := by
    have hClJ_le : (#(G.closure r J) : ℝ) ≤ r / 2 :=
      hGw.card_le_half_of_isContained hc
        ((Nat.cast_le.2 (Finset.card_le_card (G.subset_extension r J))).trans hExtJ2)
        (G.isClosure_closure hr0 J).1
    have hClJ'_le : (#(liftLeft (G'.closure r J')) : ℝ) ≤ r / 2 := by
      rw [card_liftLeft]
      exact hG'w.card_le_half_of_isContained (by positivity) hJ'card (G'.isClosure_closure hr0 J').1
    have hcard : (#(G.closure r J ∪ liftLeft (G'.closure r J')) : ℝ) ≤ r := by
      have : (#(G.closure r J ∪ liftLeft (G'.closure r J')) : ℝ) ≤
          (#(G.closure r J) : ℝ) + (#(liftLeft (G'.closure r J')) : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      linarith
    have hExtJ_sub : G.extension r J ⊆ G.extension r (J ∪ liftRight J') := by
      have hClmono : G.closure r J ⊆ G.closure r (J ∪ liftRight J') :=
        hG.closure_mono hc hr0 hJJ' Finset.subset_union_left
      exact Finset.union_subset
        (Finset.subset_union_left.trans (G.subset_extension r _))
        ((G.neighbors_mono hClmono).trans (G.neighbors_closure_subset_extension r _))
    have hbd' : G.boundary (liftLeft (G'.closure r J')) ⊆ G.extension r (J ∪ liftRight J') := by
      intro v hv
      by_cases hvE : v ∈ G.extension r J
      · exact hExtJ_sub hvE
      · have hvSdiff : v ∈ G.boundary (liftLeft (G'.closure r J')) \ G.extension r J :=
          Finset.mem_sdiff.2 ⟨hv, hvE⟩
        rw [← liftRight_boundary_deleteRight G (G.extension r J)] at hvSdiff
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvSdiff
        have hwJ' : w ∈ J' := (G'.isClosure_closure hr0 J').1.2 hw
        exact (G.subset_extension r _)
          (Finset.mem_union_right _ (Finset.mem_map.2 ⟨w, hwJ', rfl⟩))
    have hbd : G.boundary (G.closure r J ∪ liftLeft (G'.closure r J')) ⊆
        G.extension r (J ∪ liftRight J') :=
      (G.boundary_union_subset _ _).trans (Finset.union_subset
        (((G.isClosure_closure hr0 J).1.2.trans (G.subset_extension r J)).trans hExtJ_sub) hbd')
    have hsub := hGw.subset_of_isContained_of_isClosure hc hExtJJ'2 ⟨hcard, hbd⟩
      (G.isClosure_closure hr0 (G.extension r (J ∪ liftRight J')))
    rwa [hGw.closure_extension_eq hc hr0 hExtJJ'2] at hsub
  have hCl_sub : G.closure r (J ∪ liftRight J') ⊆ G.closure r J ∪ liftLeft (G'.closure r J') := by
    have hrem := hGw.leftRemaining_extension hc hr hExtJ2
    let K_L : Finset L := G.closure r (J ∪ liftRight J') \ G.closure r J
    have hK_mem : ∀ i ∈ K_L, i ∈ G.leftRemaining (G.extension r J) := fun i hi => by
      rw [hrem, Finset.mem_sdiff]
      exact ⟨Finset.mem_univ _, (Finset.mem_sdiff.1 hi).2⟩
    let fK : {a : L // a ∈ K_L} ↪ {i : L // i ∈ G.leftRemaining (G.extension r J)} :=
      ⟨fun x => ⟨x.1, hK_mem x.1 x.2⟩,
        fun _ _ h => Subtype.ext (by injection h)⟩
    let K : Finset {i : L // i ∈ G.leftRemaining (G.extension r J)} := K_L.attach.map fK
    have hliftK : liftLeft K = K_L := by
      ext i
      simp only [K, liftLeft, fK, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
      constructor
      · rintro ⟨x, _, ⟨a, ha, _, heq⟩, rfl⟩
        have hval : a = x := congrArg Subtype.val heq
        exact hval ▸ ha
      · intro hi
        exact ⟨i, hK_mem i hi, ⟨i, hi, Finset.mem_attach _ _, rfl⟩, rfl⟩
    have hKcard : (#K : ℝ) ≤ r := by
      rw [← card_liftLeft K, hliftK]
      have hle : (#K_L : ℝ) ≤ (#(G.closure r (J ∪ liftRight J')) : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card Finset.sdiff_subset)
      exact hle.trans (G.isClosure_closure hr0 _).1.1
    have hKbd : G'.boundary K ⊆ J' := by
      intro w hw
      have hwL : w.1 ∈ liftRight (G'.boundary K) := Finset.mem_map.2 ⟨w, hw, rfl⟩
      rw [liftRight_boundary_deleteRight, hliftK, Finset.mem_sdiff] at hwL
      obtain ⟨hbdK, hnotExt⟩ := hwL
      have hnoClJ : ∀ i ∈ G.closure r J, ¬ G.adj i w.1 := fun i hi hadj =>
        hnotExt (G.neighbors_closure_subset_extension r J (G.mem_neighbors.2 ⟨i, hi, hadj⟩))
      have hwBd : w.1 ∈ G.boundary (G.closure r (J ∪ liftRight J')) := by
        obtain ⟨i, ⟨hiK, hadj⟩, huniq⟩ := G.mem_boundary.1 hbdK
        refine G.mem_boundary.2 ⟨i, ⟨(Finset.mem_sdiff.1 hiK).1, hadj⟩, ?_⟩
        intro j ⟨hj, hjadj⟩
        have hjnotClJ : j ∉ G.closure r J := fun h => hnoClJ j h hjadj
        exact huniq j ⟨Finset.mem_sdiff.2 ⟨hj, hjnotClJ⟩, hjadj⟩
      have hwUnion : w.1 ∈ J ∪ liftRight J' := (G.isClosure_closure hr0 _).1.2 hwBd
      rcases Finset.mem_union.1 hwUnion with hwJ | hwJ'
      · exact False.elim (hnotExt (G.subset_extension r J hwJ))
      · obtain ⟨w', hw', heq⟩ := Finset.mem_map.1 hwJ'
        exact (Subtype.ext heq : w' = w) ▸ hw'
    have hKsub : K ⊆ G'.closure r J' :=
      hG'w.subset_of_isContained_of_isClosure (by positivity) hJ'card ⟨hKcard, hKbd⟩
        (G'.isClosure_closure hr0 J')
    intro i hi
    by_cases hiJ : i ∈ G.closure r J
    · exact Finset.mem_union_left _ hiJ
    · have hiKL : i ∈ K_L := Finset.mem_sdiff.2 ⟨hi, hiJ⟩
      rw [← hliftK] at hiKL
      obtain ⟨x, hxK, rfl⟩ := Finset.mem_map.1 hiKL
      exact Finset.mem_union_right _ (Finset.mem_map.2 ⟨x, hKsub hxK, rfl⟩)
  have hClEq : G.closure r (J ∪ liftRight J') = G.closure r J ∪ liftLeft (G'.closure r J') :=
    Finset.Subset.antisymm hCl_sub hI_sub
  refine ⟨hClEq, ?_⟩
  change (J ∪ liftRight J') ∪ G.neighbors (G.closure r (J ∪ liftRight J')) =
    G.extension r J ∪ liftRight (J' ∪ G'.neighbors (G'.closure r J'))
  rw [hClEq, G.neighbors_union]
  ext v
  simp only [liftRight, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_union]
  constructor
  · rintro ((hvJ | ⟨w, hw, rfl⟩) | (hvNJ | hvNJ'))
    · exact Or.inl (G.subset_extension r J hvJ)
    · exact Or.inr ⟨w, Or.inl hw, rfl⟩
    · exact Or.inl (G.neighbors_closure_subset_extension r J hvNJ)
    · by_cases hvE : v ∈ G.extension r J
      · exact Or.inl hvE
      · have hvS : v ∈ G.neighbors (liftLeft (G'.closure r J')) \ G.extension r J :=
          Finset.mem_sdiff.2 ⟨hvNJ', hvE⟩
        rw [← liftRight_neighbors_deleteRight G (G.extension r J)] at hvS
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvS
        exact Or.inr ⟨w, Or.inr hw, rfl⟩
  · rintro (hvE | ⟨w, hwJ' | hwN', rfl⟩)
    · rcases Finset.mem_union.1 hvE with hvJ | hvNJ
      · exact Or.inl (Or.inl hvJ)
      · exact Or.inr (Or.inl hvNJ)
    · exact Or.inl (Or.inr ⟨w, hwJ', rfl⟩)
    · have hwL : w.1 ∈ liftRight (G'.neighbors (G'.closure r J')) :=
        Finset.mem_map.2 ⟨w, hwN', rfl⟩
      rw [liftRight_neighbors_deleteRight] at hwL
      exact Or.inr (Or.inr (Finset.mem_sdiff.1 hwL).1)

/-- in an `(r, Δ, c)`-boundary expander (`c > 0`, `0 ≤ r`,
`c ≤ Δ`), for every `J ⊆ R` with `|J| ≤ c * r / 2`, we have
`|Ext_G(J)| ≤ ((1 + Δ / c) / 2) * |J|`. -/
theorem BipartiteRel.IsBoundaryExpander.card_extension_le [Finite L] [DecidableEq R]
    {G : BipartiteRel L R} {r c : ℝ} {Δ : ℕ} (hG : G.IsBoundaryExpander r Δ c) (hc : 0 < c)
    (hr : 0 ≤ r) (hcΔ : c ≤ Δ) {J : Finset R} (_hJ : (#J : ℝ) ≤ c * r / 2) :
    (#(G.extension r J) : ℝ) ≤ ((1 + (Δ : ℝ) / c) / 2) * (#J : ℝ) := by
  classical
  let S := G.closure r J
  have hS : G.IsContained r J S := (G.isClosure_closure hr J).1
  have h2N : 2 * #(G.neighbors S) ≤ #(G.boundary S) + Δ * #S := by
    have hLB : Cslib.Bipartite.IsLeftBounded G.adj Δ := by
      intro i
      have hi := hG.1 i
      have heq : Finset.univ.bipartiteAbove G.adj i = G.neighbors {i} := by
        ext v
        simp [BipartiteRel.mem_neighbors, Finset.mem_bipartiteAbove]
      rwa [heq]
    simpa [BipartiteRel.neighbors, BipartiteRel.boundary] using
      Cslib.Bipartite.two_mul_card_neighbors_le (G := G.adj) hLB S
  have hExt_eq : #(G.extension r J) = #J + #(G.neighbors S \ J) := by
    have hdisj : Disjoint J (G.neighbors S \ J) := Finset.disjoint_sdiff
    have hunion : G.extension r J = J ∪ (G.neighbors S \ J) := by
      unfold BipartiteRel.extension
      exact Finset.union_sdiff_self_eq_union.symm
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hdisj_bd : Disjoint (G.boundary S) (G.neighbors S \ J) :=
    Finset.disjoint_left.2 fun v hv1 hv2 => (Finset.mem_sdiff.1 hv2).2 (hS.2 hv1)
  have hsub_N : G.boundary S ∪ (G.neighbors S \ J) ⊆ G.neighbors S :=
    Finset.union_subset (G.boundary_subset_neighbors S) Finset.sdiff_subset
  have hbd_add : #(G.boundary S) + #(G.neighbors S \ J) ≤ #(G.neighbors S) := by
    rw [← Finset.card_union_of_disjoint hdisj_bd]
    exact Finset.card_le_card hsub_N
  have hkeyNat : 2 * #(G.neighbors S \ J) + #(G.boundary S) ≤ Δ * #S := by omega
  have hkeyR : 2 * (#(G.neighbors S \ J) : ℝ) + (#(G.boundary S) : ℝ) ≤ (Δ : ℝ) * (#S : ℝ) := by
    exact_mod_cast hkeyNat
  have hbd_ge : c * (#S : ℝ) ≤ (#(G.boundary S) : ℝ) := hG.2 S hS.1
  have hS_le : (#S : ℝ) ≤ (#J : ℝ) / c := hG.card_le_of_isContained hc hS
  have hdiff_le : 2 * (#(G.neighbors S \ J) : ℝ) ≤ ((Δ : ℝ) - c) * (#S : ℝ) := by linarith
  have hdiff_le' : 2 * (#(G.neighbors S \ J) : ℝ) ≤ ((Δ : ℝ) - c) * ((#J : ℝ) / c) :=
    hdiff_le.trans (mul_le_mul_of_nonneg_left hS_le (by linarith))
  have hExtR : (#(G.extension r J) : ℝ) = (#J : ℝ) + (#(G.neighbors S \ J) : ℝ) := by
    exact_mod_cast hExt_eq
  rw [hExtR]
  have hrew : ((Δ : ℝ) - c) * ((#J : ℝ) / c) = ((Δ : ℝ) / c - 1) * (#J : ℝ) := by
    field_simp
  linarith

end BasicOps

end BipartiteGraphs

/-! ### Linear systems over `𝔽₂` and resolution width lower bounds -/

section LinearSystems

variable {L V : Type*}

/-- A linear system `Ax = b` over `𝔽₂` indexed by equations `L` over variables `V`, using
`Cslib.Logic.PL.ParityEquation`. -/
@[ext]
structure LinearSystem (L V : Type*) where
  /-- The `i`-th parity equation `⊕_{v ∈ (eqs i).vars} x_v = (eqs i).rhs`. -/
  eqs : L → ParityEquation V

/-- An assignment `x : V → Bool` satisfies the subsystem `I ⊆ L` of `S`. -/
@[expose] def LinearSystem.SatisfiesOn (S : LinearSystem L V) (I : Finset L) (x : V → Bool) :
    Prop :=
  ∀ i ∈ I, parityOn (S.eqs i).vars x = (S.eqs i).rhs

/-- An assignment `x : V → Bool` satisfies the full linear system `S`. -/
@[expose] def LinearSystem.Satisfies (S : LinearSystem L V) (x : V → Bool) : Prop :=
  ∀ i : L, parityOn (S.eqs i).vars x = (S.eqs i).rhs

/-- A linear system `S` is satisfiable on `I ⊆ L`. -/
@[expose] def LinearSystem.IsSatisfiableOn (S : LinearSystem L V) (I : Finset L) : Prop :=
  ∃ x : V → Bool, S.SatisfiesOn I x

/-- A linear system `S` is satisfiable. -/
@[expose] def LinearSystem.IsSatisfiable (S : LinearSystem L V) : Prop :=
  ∃ x : V → Bool, S.Satisfies x

/-- The incidence bipartite graph of a linear system `S`. -/
@[expose] def LinearSystem.incidenceGraph (S : LinearSystem L V) : BipartiteRel L V where
  edges := {p | p.2 ∈ (S.eqs p.1).vars}

/-- Adjacency in `S.incidenceGraph` is membership in equation variables. -/
@[simp] theorem LinearSystem.incidenceGraph_adj (S : LinearSystem L V) (i : L) (v : V) :
    S.incidenceGraph.adj i v ↔ v ∈ (S.eqs i).vars :=
  Iff.rfl

/-- `S` is an **`(r, Δ, c)`-weakly expanding linear system** if its incidence
graph is an `(r, Δ, c)`-weak expander. -/
@[expose] def LinearSystem.IsWeaklyExpanding [Fintype V] (S : LinearSystem L V)
    (r : ℝ) (Δ : ℕ) (c : ℝ) : Prop :=
  S.incidenceGraph.IsWeakExpander r Δ c

/-- `S` is an **`(r, Δ, c)`-boundary expanding linear system** if its incidence graph is an
`(r, Δ, c)`-boundary expander. -/
@[expose] def LinearSystem.IsBoundaryExpanding [Fintype V] (S : LinearSystem L V)
    (r : ℝ) (Δ : ℕ) (c : ℝ) : Prop :=
  S.incidenceGraph.IsBoundaryExpander r Δ c

/-- The canonical CNF encoding of a linear system `S`, built via `Cslib.Logic.PL.CNF.parityOnEq`. -/
@[expose] noncomputable def LinearSystem.canonicalCNF [Fintype L] [DecidableEq V]
    (S : LinearSystem L V) : CNF V :=
  (Finset.univ : Finset L).toList.flatMap fun i =>
    CNF.parityOnEq (S.eqs i).vars (S.eqs i).rhs

/-- `x` satisfies `S.canonicalCNF` iff `x` satisfies `S`. -/
theorem LinearSystem.eval_canonicalCNF_eq_true_iff [Fintype L] [DecidableEq V]
    (S : LinearSystem L V) (x : V → Bool) :
    S.canonicalCNF.eval x = true ↔ S.Satisfies x := by
  simp only [LinearSystem.canonicalCNF, CNF.eval_flatMap_eq_true_iff, Finset.mem_toList,
    Finset.mem_univ, true_implies, CNF.eval_parityOnEq_eq_true_iff, LinearSystem.Satisfies]

/-- Every subsystem `S^I` with `|I| ≤ r` of an `(r, Δ, c)`-weakly expanding linear system
(`c > 0`) is satisfiable. -/
theorem LinearSystem.isSatisfiableOn_of_le [Fintype V] {S : LinearSystem L V}
    {r c : ℝ} {Δ : ℕ} (hS : S.IsWeaklyExpanding r Δ c) (hc : 0 < c)
    {I : Finset L} (hI : (#I : ℝ) ≤ r) : S.IsSatisfiableOn I := by
  classical
  induction hcard : #I using Nat.strong_induction_on generalizing I with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · have hIe : I = ∅ := Finset.card_eq_zero.1 hcard
      exact ⟨fun _ => false, by simp [LinearSystem.SatisfiesOn, hIe]⟩
    · have hIne : I.Nonempty := Finset.card_pos.1 (by omega)
      have hbdPos : 0 < #(S.incidenceGraph.boundary I) := by
        by_cases hhalf : (#I : ℝ) ≤ r / 2
        · exact hS.2.1 I hIne hhalf
        · push Not at hhalf
          have hpos : (0 : ℝ) < (#(S.incidenceGraph.boundary I) : ℝ) :=
            lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.2 hIne.card_pos)) (hS.2.2 I hhalf hI)
          exact Nat.cast_pos.1 hpos
      obtain ⟨v, hv⟩ := Finset.card_pos.1 hbdPos
      obtain ⟨i, ⟨hiI, hvi⟩, huniq⟩ := S.incidenceGraph.mem_boundary.1 hv
      have hI'card : #(I.erase i) < k := by
        rw [Finset.card_erase_of_mem hiI, hcard]; omega
      have hI'le : (#(I.erase i) : ℝ) ≤ r :=
        (Nat.cast_le.2 (Finset.card_le_card (Finset.erase_subset i I))).trans hI
      obtain ⟨x, hx⟩ := ih #(I.erase i) hI'card hI'le rfl
      by_cases hsat : parityOn (S.eqs i).vars x = (S.eqs i).rhs
      · refine ⟨x, fun j hj => ?_⟩
        rcases eq_or_ne j i with rfl | hji
        · exact hsat
        · exact hx j (Finset.mem_erase.2 ⟨hji, hj⟩)
      · refine ⟨Function.update x v (!x v), fun j hj => ?_⟩
        rcases eq_or_ne j i with rfl | hji
        · rw [parityOn_update_not hvi]
          cases hp : parityOn (S.eqs j).vars x <;> cases hrhs : (S.eqs j).rhs <;> simp_all
        · have hvnot : v ∉ (S.eqs j).vars := fun hvj =>
            hji (huniq j ⟨hj, hvj⟩)
          rw [parityOn_update_of_notMem hvnot]
          exact hx j (Finset.mem_erase.2 ⟨hji, hj⟩)

/-- A subsystem `I` of `S` semantically implies a clause `C`. -/
def LinearSystem.ImpliesClause (S : LinearSystem L V) (I : Finset L) (C : Clause V) : Prop :=
  ∀ x : V → Bool, S.SatisfiesOn I x → C.eval x = true

/-- Minimal-subsystem variable-cut lemma for linear systems over `𝔽₂`: if `S^I` implies `C`
and no proper subset `I.erase i` implies `C`, then `C` mentions every variable in `∂(I)`. -/
theorem LinearSystem.exists_mem_of_mem_boundary [DecidableEq L] [Fintype V]
    {S : LinearSystem L V} {I : Finset L} {C : Clause V}
    (hI : S.ImpliesClause I C) (hmin : ∀ i ∈ I, ¬ S.ImpliesClause (I.erase i) C)
    {v : V} (hv : v ∈ S.incidenceGraph.boundary I) : ∃ b : Bool, (v, b) ∈ C := by
  classical
  obtain ⟨i, ⟨hiI, hvi⟩, huniq⟩ := S.incidenceGraph.mem_boundary.1 hv
  by_contra! hnotC
  refine hmin i hiI fun x hx => ?_
  by_contra hCf
  have hxi : parityOn (S.eqs i).vars x ≠ (S.eqs i).rhs := fun heq => by
    apply hCf
    exact hI x fun j hj => by
      rcases eq_or_ne j i with rfl | hji
      · exact heq
      · exact hx j (Finset.mem_erase.2 ⟨hji, hj⟩)
  have hflipSat : S.SatisfiesOn I (Function.update x v (!x v)) := by
    intro j hj
    rcases eq_or_ne j i with rfl | hji
    · rw [parityOn_update_not hvi]
      cases hp : parityOn (S.eqs j).vars x <;> cases hrhs : (S.eqs j).rhs <;> simp_all
    · have hvnot : v ∉ (S.eqs j).vars := fun hvj => hji (huniq j ⟨hj, hvj⟩)
      rw [parityOn_update_of_notMem hvnot]
      exact hx j (Finset.mem_erase.2 ⟨hji, hj⟩)
  obtain ⟨l, hl, hval⟩ := (Clause.eval_eq_true_iff _ C).1 (hI _ hflipSat)
  have hlv : l.1 ≠ v := fun h => hnotC l.2 (by rcases l with ⟨u, b⟩; dsimp at h; subst h; exact hl)
  rw [Function.update_of_ne hlv] at hval
  exact hCf ((Clause.eval_eq_true_iff x C).2 ⟨l, hl, hval⟩)

/-- If `S` is an unsatisfiable
`(r, Δ, c)`-weakly expanding linear system (`c > 0`, `1 ≤ r`), then every resolution refutation
of `S.canonicalCNF` has width at least `c * r / 2`. -/
theorem LinearSystem.weak_expanding_resolution_width_ge [Fintype L] [Fintype V] [DecidableEq V]
    {S : LinearSystem L V} {r c : ℝ} {Δ w : ℕ}
    (hS : S.IsWeaklyExpanding r Δ c) (hc : 0 < c) (hr : 1 ≤ r)
    (_hunsat : ¬ S.IsSatisfiable) (href : S.canonicalCNF.RefutableInWidth w) :
    c * r / 2 ≤ (w : ℝ) := by
  classical
  obtain ⟨ls, hproof, hnil, hw⟩ := href
  let μ : Clause V → ℕ := fun C => sInf {k : ℕ | ∃ I : Finset L, #I = k ∧ S.ImpliesClause I C}
  have hμ_le : ∀ {I : Finset L} {C : Clause V}, S.ImpliesClause I C → μ C ≤ #I :=
    fun h => Nat.sInf_le ⟨_, rfl, h⟩
  have hμ_mem : ∀ {C : Clause V}, (∃ I : Finset L, S.ImpliesClause I C) →
      ∃ I : Finset L, #I = μ C ∧ S.ImpliesClause I C := by
    intro C ⟨I, hI⟩
    have hne : ({k : ℕ | ∃ I : Finset L, #I = k ∧ S.ImpliesClause I C}).Nonempty :=
      ⟨#I, I, rfl, hI⟩
    exact Nat.sInf_mem hne
  have hall_imp : ∀ C ∈ ls, S.ImpliesClause Finset.univ C := by
    intro C hC x hx
    have hCNF : S.canonicalCNF.eval x = true :=
      (S.eval_canonicalCNF_eq_true_iff x).2 fun i => hx i (Finset.mem_univ i)
    exact (hproof.derives hC).eval_eq_true hCNF
  have hax_le : ∀ C ∈ S.canonicalCNF, μ C ≤ 1 := by
    intro C hC
    rw [LinearSystem.canonicalCNF, List.mem_flatMap] at hC
    obtain ⟨i, -, hCi⟩ := hC
    have himp : S.ImpliesClause {i} C := fun x hx => by
      have heq : parityOn (S.eqs i).vars x = (S.eqs i).rhs := hx i (Finset.mem_singleton_self i)
      exact (CNF.eval_eq_true_iff x _).1 ((CNF.eval_parityOnEq_eq_true_iff _ _ x).2 heq) C hCi
    exact (hμ_le himp).trans_eq (Finset.card_singleton i)
  have hnil_gt : r < (μ [] : ℝ) := by
    obtain ⟨I, hIcard, hIimp⟩ := hμ_mem ⟨Finset.univ, hall_imp [] hnil⟩
    by_contra hle
    push Not at hle
    rw [← hIcard] at hle
    obtain ⟨x, hx⟩ := S.isSatisfiableOn_of_le hS hc hle
    exact Bool.false_ne_true (hIimp x hx)
  have hex_mid : ∀ {ls' : List (Clause V)}, S.canonicalCNF.IsProof ls' →
      (∃ C ∈ ls', r / 2 < (μ C : ℝ)) →
      ∃ C ∈ ls', r / 2 < (μ C : ℝ) ∧ (μ C : ℝ) ≤ r := by
    intro ls' hp
    induction hp with
    | nil => rintro ⟨_, h, _⟩; simp at h
    | mem _ hCF ih =>
      rintro ⟨D, hD, hDgt⟩
      rcases List.mem_cons.1 hD with rfl | hD'
      · refine ⟨D, List.mem_cons_self, hDgt, ?_⟩
        have h1 : (μ D : ℝ) ≤ 1 := by exact_mod_cast hax_le D hCF
        linarith
      · obtain ⟨E, hE, hE1, hE2⟩ := ih ⟨D, hD', hDgt⟩
        exact ⟨E, List.mem_cons_of_mem _ hE, hE1, hE2⟩
    | @resolvent ls₀ C₁ C₂ v hls₀ h₁ h₂ _ _ ih =>
      rintro ⟨D, hD, hDgt⟩
      rcases List.mem_cons.1 hD with rfl | hD'
      · by_cases h1 : r / 2 < (μ C₁ : ℝ)
        · obtain ⟨E, hE, hE1, hE2⟩ := ih ⟨C₁, h₁, h1⟩
          exact ⟨E, List.mem_cons_of_mem _ hE, hE1, hE2⟩
        · by_cases h2 : r / 2 < (μ C₂ : ℝ)
          · obtain ⟨E, hE, hE1, hE2⟩ := ih ⟨C₂, h₂, h2⟩
            exact ⟨E, List.mem_cons_of_mem _ hE, hE1, hE2⟩
          · push Not at h1 h2
            refine ⟨C₁.resolvent C₂ v, List.mem_cons_self, hDgt, ?_⟩
            have hex₁ : ∃ I, S.ImpliesClause I C₁ := ⟨Finset.univ, fun x hx =>
              (hls₀.derives h₁).eval_eq_true
                ((S.eval_canonicalCNF_eq_true_iff x).2 fun i => hx i (Finset.mem_univ i))⟩
            have hex₂ : ∃ I, S.ImpliesClause I C₂ := ⟨Finset.univ, fun x hx =>
              (hls₀.derives h₂).eval_eq_true
                ((S.eval_canonicalCNF_eq_true_iff x).2 fun i => hx i (Finset.mem_univ i))⟩
            obtain ⟨I₁, hI₁card, hI₁⟩ := hμ_mem hex₁
            obtain ⟨I₂, hI₂card, hI₂⟩ := hμ_mem hex₂
            have hres : S.ImpliesClause (I₁ ∪ I₂) (C₁.resolvent C₂ v) := fun x hx =>
              Clause.eval_resolvent v
                (hI₁ x fun i hi => hx i (Finset.mem_union_left _ hi))
                (hI₂ x fun i hi => hx i (Finset.mem_union_right _ hi))
            have hle : μ (C₁.resolvent C₂ v) ≤ μ C₁ + μ C₂ := by
              calc μ (C₁.resolvent C₂ v) ≤ #(I₁ ∪ I₂) := hμ_le hres
                _ ≤ #I₁ + #I₂ := Finset.card_union_le I₁ I₂
                _ = μ C₁ + μ C₂ := by rw [hI₁card, hI₂card]
            have hleR : (μ (C₁.resolvent C₂ v) : ℝ) ≤ (μ C₁ : ℝ) + (μ C₂ : ℝ) := by
              exact_mod_cast hle
            linarith
      · obtain ⟨E, hE, hE1, hE2⟩ := ih ⟨D, hD', hDgt⟩
        exact ⟨E, List.mem_cons_of_mem _ hE, hE1, hE2⟩
  obtain ⟨C, hC, hCgt, hCle⟩ := hex_mid hproof ⟨[], hnil, by linarith⟩
  obtain ⟨I, hIcard, hIimp⟩ := hμ_mem ⟨Finset.univ, hall_imp C hC⟩
  have hmin : ∀ i ∈ I, ¬ S.ImpliesClause (I.erase i) C := by
    intro i hi hErase
    have h1 : μ C ≤ #(I.erase i) := hμ_le hErase
    have h2 : #(I.erase i) < #I := Finset.card_erase_lt_of_mem hi
    omega
  choose! b hb using fun v (hv : v ∈ S.incidenceGraph.boundary I) =>
    S.exists_mem_of_mem_boundary hIimp hmin hv
  have hbd_le_w : #(S.incidenceGraph.boundary I) ≤ C.width :=
    Finset.card_le_card_of_injOn (fun v => (v, b v))
      (fun v hv => List.mem_toFinset.2 (hb v hv))
      (fun _ _ _ _ heq => congrArg Prod.fst heq)
  have hIgt : r / 2 < (#I : ℝ) := by rwa [hIcard]
  have hIle : (#I : ℝ) ≤ r := by rwa [hIcard]
  have hexp : c * (#I : ℝ) ≤ (#(S.incidenceGraph.boundary I) : ℝ) := hS.2.2 I hIgt hIle
  have hCw : (C.width : ℝ) ≤ (w : ℝ) := Nat.cast_le.2 (hw C hC)
  have hbdR : (#(S.incidenceGraph.boundary I) : ℝ) ≤ (C.width : ℝ) := Nat.cast_le.2 hbd_le_w
  nlinarith

end LinearSystems

end CslibFrontier.Foundations.Combinatorics.Expander
