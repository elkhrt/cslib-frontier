module

public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Complex Orthogonal Rank of Simple Graphs and NP-Hardness

Defines complex orthonormal representations (`HasOrthogonalRep`) and orthogonal rank
(`orthogonalRank`) of finite simple graphs, proves the clique-number lower bound, chromatic-number
upper bound, and suspension identity `ξ(G + K_t) = ξ(G) + t`, and establishes NP-hardness of
deciding `ξ(G) ≤ k` for every integer `k ≥ 3` via Peeters's 6-vertex edge gadget from 3-coloring
and graph suspension.
-/

public section

namespace CslibFrontier.Computability.Complexity.Problems.Graph

open Finset Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section OrthogonalRank

variable {V W : Type*}

/-- A `d`-dimensional complex orthonormal representation of a simple graph `G` assigns a unit
vector in `ℂ^d` to each vertex such that adjacent vertices receive orthogonal vectors. -/
@[expose] def HasOrthogonalRep (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ φ : V → EuclideanSpace ℂ (Fin d),
    (∀ u, ‖φ u‖ = 1) ∧ ∀ u v, G.Adj u v → inner ℂ (φ u) (φ v) = 0

/-- Equivalence between unit-vector and nonzero-vector complex orthogonal representations. -/
theorem hasOrthogonalRep_iff_exists_ne_zero (G : SimpleGraph V) (d : ℕ) :
    HasOrthogonalRep G d ↔
      ∃ f : V → Fin d → ℂ, (∀ u, f u ≠ 0) ∧
        ∀ u v, G.Adj u v → ∑ k : Fin d, star (f u k) * f v k = 0 := by
  constructor
  · rintro ⟨φ, hnorm, horth⟩
    refine ⟨fun u ↦ (φ u).ofLp, fun u h0 ↦ ?_, fun u v huv ↦ ?_⟩
    · have h1 := hnorm u
      have hφ : φ u = 0 := WithLp.ofLp_injective 2 h0
      rw [hφ, norm_zero] at h1
      exact zero_ne_one h1
    · have h := horth u v huv
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
  · rintro ⟨f, hne, horth⟩
    let v : V → EuclideanSpace ℂ (Fin d) := fun u ↦ WithLp.toLp 2 (f u)
    have hv : ∀ u, ‖v u‖ ≠ 0 := fun u h0 ↦ hne u (by
      have := norm_eq_zero.mp h0
      exact congrArg WithLp.ofLp this)
    refine ⟨fun u ↦ ((‖v u‖⁻¹ : ℝ) : ℂ) • v u, fun u ↦ ?_, fun u w huw ↦ ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (hv u)]
    · rw [inner_smul_left, inner_smul_right]
      have h0 : inner ℂ (v u) (v w) = 0 := by
        simpa [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using horth u w huw
      rw [h0, mul_zero, mul_zero]

/-- Monotonicity of complex orthonormal representability in ambient dimension. -/
theorem HasOrthogonalRep.mono {G : SimpleGraph V} {d d' : ℕ} (h : HasOrthogonalRep G d)
    (hle : d ≤ d') : HasOrthogonalRep G d' := by
  rw [hasOrthogonalRep_iff_exists_ne_zero] at h ⊢
  obtain ⟨f, hne, horth⟩ := h
  let g : V → Fin d' → ℂ := fun u k ↦ if hk : k.val < d then f u ⟨k.val, hk⟩ else 0
  refine ⟨g, fun u hg ↦ hne u (funext fun k ↦ by
    simpa [g, k.isLt] using congr_fun hg (Fin.castLE hle k)), fun u v huv ↦ ?_⟩
  have hfilt : (∑ k : Fin d', star (g u k) * g v k) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin d' ↦ k.val < d), star (g u k) * g v k := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k.val < d <;> simp [g, hk]
  rw [hfilt, ← horth u v huv]
  exact (Finset.sum_bij (fun (k : Fin d) _ ↦ Fin.castLE hle k) (fun k _ ↦ by simp [k.isLt])
    (fun _ _ _ _ h ↦ Fin.castLE_injective hle h)
    (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun k _ ↦ by simp [g, k.isLt])).symm

/-- Subgraphs inherit complex orthonormal representations. -/
theorem HasOrthogonalRep.anti {G H : SimpleGraph V} {d : ℕ} (h : HasOrthogonalRep H d)
    (hle : G ≤ H) : HasOrthogonalRep G d :=
  let ⟨φ, hnorm, horth⟩ := h
  ⟨φ, hnorm, fun u v huv ↦ horth u v (hle huv)⟩

/-- Pulling back a complex orthonormal representation along a graph homomorphism. -/
theorem HasOrthogonalRep.comap {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (h : HasOrthogonalRep H d) (f : G →g H) : HasOrthogonalRep G d :=
  let ⟨φ, hnorm, horth⟩ := h
  ⟨fun v ↦ φ (f v), fun v ↦ hnorm (f v), fun u v huv ↦ horth (f u) (f v) (f.map_rel huv)⟩

/-- Graph isomorphisms preserve `d`-dimensional complex orthonormal representability. -/
theorem HasOrthogonalRep.congr {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ} (e : G ≃g H) :
    HasOrthogonalRep G d ↔ HasOrthogonalRep H d :=
  ⟨fun h ↦ h.comap e.symm.toHom, fun h ↦ h.comap e.toHom⟩

/-- A graph has a `0`-dimensional orthonormal representation iff its vertex set is empty. -/
@[simp]
theorem hasOrthogonalRep_zero_iff (G : SimpleGraph V) : HasOrthogonalRep G 0 ↔ IsEmpty V := by
  rw [hasOrthogonalRep_iff_exists_ne_zero]
  exact ⟨fun ⟨_, hne, _⟩ ↦ ⟨fun u ↦ hne u (funext fun k ↦ Fin.elim0 k)⟩,
    fun _ ↦ ⟨fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u⟩⟩

/-- Every proper `d`-coloring induces a `d`-dimensional complex orthonormal representation. -/
theorem HasOrthogonalRep.of_coloring {G : SimpleGraph V} {d : ℕ} (C : G.Coloring (Fin d)) :
    HasOrthogonalRep G d := by
  refine ⟨fun u ↦ EuclideanSpace.single (C u) 1, fun u ↦ by simp, fun u v huv ↦ ?_⟩
  rw [EuclideanSpace.inner_single_left, PiLp.ofLp_single, Pi.single_eq_of_ne (C.valid huv),
    mul_zero]

/-- Every `d`-colorable graph admits a `d`-dimensional complex orthonormal representation. -/
theorem HasOrthogonalRep.of_colorable {G : SimpleGraph V} {d : ℕ} (hc : G.Colorable d) :
    HasOrthogonalRep G d :=
  let ⟨C⟩ := hc
  HasOrthogonalRep.of_coloring C

/-- Every finite simple graph admits an orthonormal representation in dimension `|V|`. -/
theorem exists_hasOrthogonalRep_card [Fintype V] (G : SimpleGraph V) :
    HasOrthogonalRep G (Fintype.card V) :=
  HasOrthogonalRep.of_colorable G.colorable_of_fintype

/-- The complex orthogonal rank `ξ(G)` of a finite simple graph `G`: the minimum dimension `d`
admitting a `d`-dimensional complex orthonormal representation of `G`. -/
noncomputable def orthogonalRank [Fintype V] (G : SimpleGraph V) : ℕ :=
  @Nat.find _ (Classical.decPred _) ⟨Fintype.card V, exists_hasOrthogonalRep_card G⟩

/-- Every finite simple graph has a complex orthonormal representation in dimension `ξ(G)`. -/
theorem hasOrthogonalRep_orthogonalRank [Fintype V] (G : SimpleGraph V) :
    HasOrthogonalRep G (orthogonalRank G) :=
  @Nat.find_spec _ (Classical.decPred _) ⟨Fintype.card V, exists_hasOrthogonalRep_card G⟩

/-- Upper bound on `orthogonalRank` from an explicit orthonormal representation. -/
theorem orthogonalRank_le_of_hasOrthogonalRep [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (h : HasOrthogonalRep G d) : orthogonalRank G ≤ d :=
  @Nat.find_min' _ (Classical.decPred _) ⟨Fintype.card V, exists_hasOrthogonalRep_card G⟩ d h

/-- Characterization of `orthogonalRank G ≤ d`. -/
theorem orthogonalRank_le_iff [Fintype V] {G : SimpleGraph V} {d : ℕ} :
    orthogonalRank G ≤ d ↔ HasOrthogonalRep G d :=
  ⟨fun hle ↦ (hasOrthogonalRep_orthogonalRank G).mono hle, orthogonalRank_le_of_hasOrthogonalRep⟩

/-- Every nonempty finite simple graph has strictly positive orthogonal rank. -/
theorem orthogonalRank_pos [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    0 < orthogonalRank G := by
  by_contra h0
  exact not_isEmpty_of_nonempty V ((hasOrthogonalRep_zero_iff G).mp
    ((Nat.eq_zero_of_not_pos h0) ▸ hasOrthogonalRep_orthogonalRank G))

/-- The orthogonal rank of a finite graph is at most its number of vertices. -/
theorem orthogonalRank_le_card [Fintype V] (G : SimpleGraph V) :
    orthogonalRank G ≤ Fintype.card V :=
  orthogonalRank_le_of_hasOrthogonalRep (exists_hasOrthogonalRep_card G)

/-- Monotonicity of orthogonal rank under subgraph inclusion. -/
@[gcongr]
theorem orthogonalRank_mono [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    orthogonalRank G ≤ orthogonalRank H :=
  orthogonalRank_le_of_hasOrthogonalRep ((hasOrthogonalRep_orthogonalRank H).anti h)

/-- Graph homomorphisms give an inequality on orthogonal rank. -/
theorem orthogonalRank_le_of_hom [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) : orthogonalRank G ≤ orthogonalRank H :=
  orthogonalRank_le_of_hasOrthogonalRep ((hasOrthogonalRep_orthogonalRank H).comap f)

/-- Graph isomorphisms preserve complex orthogonal rank. -/
theorem Iso.orthogonalRank_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : orthogonalRank G = orthogonalRank H :=
  le_antisymm (orthogonalRank_le_of_hom e.toHom) (orthogonalRank_le_of_hom e.symm.toHom)

/-- The orthogonal rank is bounded above by the chromatic number: `ξ(G) ≤ χ(G)`. -/
theorem orthogonalRank_le_chromaticNumber [Fintype V] (G : SimpleGraph V) :
    orthogonalRank G ≤ G.chromaticNumber.toNat :=
  orthogonalRank_le_of_hasOrthogonalRep
    (HasOrthogonalRep.of_colorable G.colorable_chromaticNumber_of_fintype)

/-- Every clique of `G` has cardinality at most `ξ(G)`. -/
theorem card_le_orthogonalRank_of_isClique [Fintype V] {G : SimpleGraph V} {s : Finset V}
    (hs : G.IsClique (s : Set V)) : s.card ≤ orthogonalRank G := by
  classical
  obtain ⟨φ, hnorm, horth⟩ := hasOrthogonalRep_orthogonalRank G
  have hO : Orthonormal ℂ (fun v : s ↦ φ v.1) := by
    rw [orthonormal_iff_ite]
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    by_cases huv : u = v
    · subst huv
      simp [inner_self_eq_norm_sq_to_K, hnorm u]
    · have hne : (⟨u, hu⟩ : s) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
      simp only [hne, ↓reduceIte]
      exact horth u v (hs hu hv huv)
  have hli := hO.linearIndependent
  have hcard := hli.fintype_card_le_finrank
  simpa [Fintype.card_coe, finrank_euclideanSpace_fin] using hcard

/-- The clique number lower bounds the orthogonal rank: `ω(G) ≤ ξ(G)`. -/
theorem cliqueNum_le_orthogonalRank [Fintype V] (G : SimpleGraph V) :
    G.cliqueNum ≤ orthogonalRank G := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  exact card_le_orthogonalRank_of_isClique hs.isClique

/-- The `t`-fold suspension `∇^t G` of `G`: adds `t` universal vertices pairwise adjacent to each
other and to every vertex of `G`. -/
@[expose] def suspensionGraph (G : SimpleGraph V) (t : ℕ) : SimpleGraph (V ⊕ Fin t) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr i, Sum.inr j => i ≠ j
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm, ne_comm]⟩
  loopless := ⟨fun x h ↦ by
    cases x <;> simp_all⟩

/-- Suspension shifts complex orthogonal rank by `t`: `ξ(∇^t G) = ξ(G) + t`. -/
theorem orthogonalRank_suspensionGraph [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    orthogonalRank (suspensionGraph G t) = orthogonalRank G + t := by
  classical
  refine le_antisymm ?_ ?_
  · set d := orthogonalRank G
    obtain ⟨φ, hnorm, horth⟩ := hasOrthogonalRep_orthogonalRank G
    let pad : V → EuclideanSpace ℂ (Fin (d + t)) := fun u ↦
      WithLp.toLp 2 fun k : Fin (d + t) ↦
        if hk : k.val < d then (φ u).ofLp ⟨k.val, hk⟩ else 0
    have hpad_inner : ∀ u v : V, inner ℂ (pad u) (pad v) = inner ℂ (φ u) (φ v) := fun u v ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct]
      simp only [Pi.star_apply]
      have hfilt :
          (∑ k : Fin (d + t), (pad v).ofLp k * star ((pad u).ofLp k)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (d + t) ↦ k.val < d),
            (pad v).ofLp k * star ((pad u).ofLp k) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp [pad]; split_ifs <;> simp
      rw [hfilt]
      exact Finset.sum_bij (fun k hk ↦ (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin d))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
        (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩,
          Fin.ext rfl⟩)
        (fun k hk ↦ by simp [pad, (Finset.mem_filter.mp hk).2])
    refine orthogonalRank_le_of_hasOrthogonalRep ⟨fun x ↦ match x with
      | Sum.inl u => pad u
      | Sum.inr i => EuclideanSpace.single ⟨d + i.val, by omega⟩ 1, ?_, ?_⟩
    · rintro (u | i)
      · have hsq : ((‖pad u‖ ^ 2 : ℝ) : ℂ) = ((‖φ u‖ ^ 2 : ℝ) : ℂ) := by
          have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (pad u)
          have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (φ u)
          rw [hpad_inner] at h1
          simpa [Complex.ofReal_pow] using h1.symm.trans h2
        have hsq' : ‖pad u‖ ^ 2 = 1 ^ 2 := by
          rw [← hnorm u]; exact Complex.ofReal_injective hsq
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq'
      · simp
    · rintro (u | i) (v | j) hxy
      · rw [hpad_inner]; exact horth u v hxy
      · rw [EuclideanSpace.inner_single_right]; simp [pad, show ¬ (d + j.val < d) by omega]
      · rw [EuclideanSpace.inner_single_left]; simp [pad, show ¬ (d + i.val < d) by omega]
      · rw [EuclideanSpace.inner_single_left, PiLp.ofLp_single]
        have hne : (⟨d + j.val, by omega⟩ : Fin (d + t)) ≠ ⟨d + i.val, by omega⟩ := fun h ↦
          hxy (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)).symm
        rw [Pi.single_eq_of_ne hne.symm, mul_zero]
  · set D := orthogonalRank (suspensionGraph G t)
    obtain ⟨φ, hnorm, horth⟩ := hasOrthogonalRep_orthogonalRank (suspensionGraph G t)
    let W : Submodule ℂ (EuclideanSpace ℂ (Fin D)) :=
      Submodule.span ℂ (Set.range fun i : Fin t ↦ φ (Sum.inr i))
    have hO : Orthonormal ℂ (fun i : Fin t ↦ φ (Sum.inr i)) := by
      rw [orthonormal_iff_ite]
      intro i j
      by_cases hij : i = j
      · subst hij; simp [inner_self_eq_norm_sq_to_K, hnorm]
      · simp only [hij, ↓reduceIte]
        exact horth (Sum.inr i) (Sum.inr j) hij
    have hfinW : Module.finrank ℂ W = t := by
      rw [finrank_span_eq_card hO.linearIndependent, Fintype.card_fin]
    have hle : t ≤ D := by
      have h := Submodule.finrank_le W
      rw [hfinW, finrank_euclideanSpace_fin] at h
      exact h
    have hfinWperp : Module.finrank ℂ Wᗮ = D - t := by
      have hsum := Submodule.finrank_add_finrank_orthogonal W
      rw [hfinW, finrank_euclideanSpace_fin] at hsum
      omega
    let b := (stdOrthonormalBasis ℂ Wᗮ).reindex (finCongr hfinWperp)
    have hmem : ∀ u : V, φ (Sum.inl u) ∈ Wᗮ := fun u ↦ by
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
      rintro _ ⟨i, rfl⟩
      exact horth (Sum.inr i) (Sum.inl u) trivial
    have hrep : HasOrthogonalRep G (D - t) :=
      ⟨fun u ↦ b.repr ⟨φ (Sum.inl u), hmem u⟩,
        fun u ↦ by rw [LinearIsometryEquiv.norm_map]; exact hnorm (Sum.inl u),
        fun u v huv ↦ by rw [LinearIsometryEquiv.inner_map_map]; exact horth (Sum.inl u) _ huv⟩
    have hle' := orthogonalRank_le_of_hasOrthogonalRep hrep
    omega

end OrthogonalRank

/-! ### 1. Decision Problem `OrthogonalRankLe k` -/

/-- The decision problem of determining whether a finite graph has complex orthogonal rank at
most `k` (`ξ(G) ≤ k`). -/
def OrthogonalRankLe (k : ℕ) : Set Graph :=
  {G | HasOrthogonalRep G.induced k}

/-- Equivalent characterization of `OrthogonalRankLe k` via `orthogonalRank G.induced ≤ k`. -/
theorem mem_orthogonalRankLe_iff {k : ℕ} {G : Graph} :
    G ∈ OrthogonalRankLe k ↔ orthogonalRank G.induced ≤ k :=
  (orthogonalRank_le_iff (G := G.induced)).symm

/-! ### 2. Peeters' Gadget Reduction (`fig:gadget`, the result) -/

/-- Vertex label for an original vertex `v` in Peeters' gadget graph. -/
private def peetersOrig (v : ℕ) : ℕ := Nat.pair 0 v

/-- Vertex label for the `r`-th auxiliary vertex (`r ∈ {0, 1, 2, 3}` for `a, b, c, d`) of the
gadget `H_{u, w}` attached to distinct vertices `u, w`. -/
private def peetersAux (u w r : ℕ) : ℕ := Nat.pair 1 (Nat.pair (Nat.pair u w) r)

/-- The 4 auxiliary vertices of Peeters' gadget `H_{u, w}`. -/
private def peetersGadgetVerts (u w : ℕ) : List ℕ :=
  [peetersAux u w 0, peetersAux u w 1, peetersAux u w 2, peetersAux u w 3]

/-- The 9 edges of Peeters' gadget `H_{u, w}` (Figure 1, `fig:gadget`):
triangles `(u, a, b)` and `(w, c, d)`, plus cross-edges `(u, d)`, `(b, c)`, `(a, w)`. -/
private def peetersGadgetEdges (u w : ℕ) : List (ℕ × ℕ) :=
  let a := peetersAux u w 0
  let b := peetersAux u w 1
  let c := peetersAux u w 2
  let d := peetersAux u w 3
  [(peetersOrig u, a), (b, a), (peetersOrig u, b),
   (peetersOrig w, c), (d, c), (peetersOrig w, d),
   (peetersOrig u, d), (b, c), (a, peetersOrig w)]

/-- Ordered pairs of distinct vertices `(u, w)` from `G.vertices`. -/
private def distinctPairs (vs : List ℕ) : List (ℕ × ℕ) :=
  vs.flatMap fun u ↦ (vs.filter fun w ↦ decide (u ≠ w)).map fun w ↦ (u, w)

/-- Peeters' polynomial-time reduction `G ↦ G'` adding gadget `H_{u, w}` for each pair of distinct
declared vertices `(u, w)` of `G`. -/
def peetersReduction (G : Graph) : Graph :=
  ⟨G.vertices.map peetersOrig ++
      (distinctPairs G.vertices).flatMap (fun p ↦ peetersGadgetVerts p.1 p.2),
   G.edges.map (fun e ↦ (peetersOrig e.1, peetersOrig e.2)) ++
     (distinctPairs G.vertices).flatMap (fun p ↦ peetersGadgetEdges p.1 p.2)⟩

private theorem peetersOrig_injective : Function.Injective peetersOrig := fun u v h ↦ by
  have := congrArg Nat.unpair h; simpa [peetersOrig] using this

private theorem peetersOrig_ne_peetersAux (v u w r : ℕ) : peetersOrig v ≠ peetersAux u w r := by
  intro h; have := congrArg (fun n ↦ n.unpair.1) h; simp [peetersOrig, peetersAux] at this

private theorem peetersAux_injective {u₁ w₁ r₁ u₂ w₂ r₂ : ℕ}
    (h : peetersAux u₁ w₁ r₁ = peetersAux u₂ w₂ r₂) : u₁ = u₂ ∧ w₁ = w₂ ∧ r₁ = r₂ := by
  have h1 := congrArg (fun n ↦ n.unpair.2) h
  simp only [peetersAux, Nat.unpair_pair] at h1
  have h2 := congrArg Nat.unpair h1
  simp only [Nat.unpair_pair, Prod.mk.injEq] at h2
  have h3 := congrArg Nat.unpair h2.1
  simp only [Nat.unpair_pair, Prod.mk.injEq] at h3
  exact ⟨h3.1, h3.2, h2.2⟩

private theorem mem_distinctPairs {vs : List ℕ} {p : ℕ × ℕ} :
    p ∈ distinctPairs vs ↔ p.1 ∈ vs ∧ p.2 ∈ vs ∧ p.1 ≠ p.2 := by
  simp only [distinctPairs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, w, ⟨hw, hne⟩, rfl⟩; exact ⟨hu, hw, hne⟩
  · rintro ⟨hu, hw, hne⟩; exact ⟨p.1, hu, p.2, ⟨hw, hne⟩, rfl⟩

/-- Core linear-algebra rigidity of Peeters' 6-vertex gadget `H_{u, w}` in `ℂ^3`:
if unit vectors `vu, vw, va, vb, vc, vd ∈ ℂ^3` satisfy the 9 gadget orthogonalities, then either
`vu` and `vw` are collinear (span the same 1-dimensional subspace) or `vu ⟂ vw`. -/
private theorem peeters_gadget_dichotomy {vu vw va vb vc vd : EuclideanSpace ℂ (Fin 3)}
    (hu : ‖vu‖ = 1) (_hw : ‖vw‖ = 1) (ha : ‖va‖ = 1) (hb : ‖vb‖ = 1) (hc : ‖vc‖ = 1) (hd : ‖vd‖ = 1)
    (hua : inner ℂ vu va = 0) (hba : inner ℂ vb va = 0) (hub : inner ℂ vu vb = 0)
    (hwc : inner ℂ vw vc = 0) (hdc : inner ℂ vd vc = 0) (hwd : inner ℂ vw vd = 0)
    (hud : inner ℂ vu vd = 0) (hbc : inner ℂ vb vc = 0) (haw : inner ℂ va vw = 0) :
    inner ℂ vu vw = 0 ∨ ∃ α : ℂ, vw = α • vu := by
  let f : Fin 3 → EuclideanSpace ℂ (Fin 3) := ![vu, va, vb]
  have hba' : inner ℂ va vb = 0 := by rw [← inner_conj_symm, hba, map_zero]
  have hau' : inner ℂ va vu = 0 := by rw [← inner_conj_symm, hua, map_zero]
  have hbu' : inner ℂ vb vu = 0 := by rw [← inner_conj_symm, hub, map_zero]
  have hO : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, inner_self_eq_norm_sq_to_K, hu, ha, hb, hua, hub, hba, hba', hau', hbu']
  have hspan_top : Submodule.span ℂ (Set.range f) = ⊤ := by
    have hcard : Module.finrank ℂ (Submodule.span ℂ (Set.range f)) =
        Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) := by
      rw [finrank_span_eq_card hO.linearIndependent, Fintype.card_fin, finrank_euclideanSpace_fin]
    exact Submodule.eq_top_of_finrank_eq hcard
  have hexpand : ∀ v : EuclideanSpace ℂ (Fin 3),
      v = inner ℂ vu v • vu + inner ℂ va v • va + inner ℂ vb v • vb := fun v ↦ by
    let b : Module.Basis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
      Module.Basis.mk hO.linearIndependent (le_of_eq hspan_top.symm)
    have hb_val : ∀ i : Fin 3, b i = f i := fun i ↦ by simp [b]
    have hsum : ∑ i : Fin 3, b.repr v i • f i = v := by
      simpa only [hb_val] using b.sum_repr v
    rw [Fin.sum_univ_three] at hsum
    dsimp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsum
    have hcu : b.repr v 0 = inner ℂ vu v := by
      conv_rhs => rw [← hsum]
      simp [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu, hua, hub]
    have hca : b.repr v 1 = inner ℂ va v := by
      conv_rhs => rw [← hsum]
      simp [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ha, hau', hba']
    have hcb : b.repr v 2 = inner ℂ vb v := by
      conv_rhs => rw [← hsum]
      simp [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hb, hbu', hba]
    rw [← hcu, ← hca, ← hcb]
    exact hsum.symm
  have hvw_eq : vw = inner ℂ vu vw • vu + inner ℂ vb vw • vb := by
    have h := hexpand vw
    rw [haw, zero_smul, add_zero] at h
    exact h
  have hvc_eq : vc = inner ℂ vu vc • vu + inner ℂ va vc • va := by
    have h := hexpand vc
    rw [hbc, zero_smul, add_zero] at h
    exact h
  have hvd_eq : vd = inner ℂ va vd • va + inner ℂ vb vd • vb := by
    have h := hexpand vd
    rw [hud, zero_smul, zero_add] at h
    exact h
  by_cases hα : inner ℂ vu vw = 0
  · exact Or.inl hα
  · by_cases hβ : inner ℂ vb vw = 0
    · exact Or.inr ⟨inner ℂ vu vw, by simpa [hβ] using hvw_eq⟩
    · exfalso
      have hwc_exp : inner ℂ vw vc = star (inner ℂ vu vw) * inner ℂ vu vc := by
        conv_lhs => rw [hvw_eq, hvc_eq]
        simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hu, hua, hbu', hba]
        ring
      have hwd_exp : inner ℂ vw vd = star (inner ℂ vb vw) * inner ℂ vb vd := by
        conv_lhs => rw [hvw_eq, hvd_eq]
        simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hb, hua, hub, hba]
        ring
      have huc0 : inner ℂ vu vc = 0 :=
        (mul_eq_zero.mp (hwc_exp.symm.trans hwc)).resolve_left (star_ne_zero.mpr hα)
      have hbd0 : inner ℂ vb vd = 0 :=
        (mul_eq_zero.mp (hwd_exp.symm.trans hwd)).resolve_left (star_ne_zero.mpr hβ)
      have hvc_a : vc = inner ℂ va vc • va := by simpa [huc0] using hvc_eq
      have hvd_a : vd = inner ℂ va vd • va := by simpa [hbd0] using hvd_eq
      have hcd0 : star (inner ℂ va vd) * inner ℂ va vc = 0 := by
        have h := hdc
        rw [hvd_a, hvc_a, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, ha] at h
        simpa using h
      rcases mul_eq_zero.mp hcd0 with h1 | h2
      · have : vd = 0 := by rw [hvd_a, star_eq_zero.mp h1, zero_smul]
        rw [this, norm_zero] at hd; exact zero_ne_one hd
      · have : vc = 0 := by rw [hvc_a, h2, zero_smul]
        rw [this, norm_zero] at hc; exact zero_ne_one hc

/-- **Correctness of Peeters' reduction**:
`peetersReduction G ∈ OrthogonalRankLe 3 ↔ G ∈ ThreeColoring`. -/
theorem peetersReduction_mem_iff (G : Graph) :
    peetersReduction G ∈ OrthogonalRankLe 3 ↔ G ∈ ThreeColoring := by
  classical
  constructor
  · intro hrep
    rw [mem_KColoring_iff]
    obtain ⟨φ, hnorm, horth⟩ := hrep
    have hmem_orig : ∀ {v}, v ∈ G.vertices → peetersOrig v ∈ (peetersReduction G).vertices :=
      fun {v} hv ↦ List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
    have hmem_aux : ∀ {u w r}, u ∈ G.vertices → w ∈ G.vertices → u ≠ w → r < 4 →
        peetersAux u w r ∈ (peetersReduction G).vertices := fun {u w r} hu hw hne hr ↦ by
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(u, w),
        mem_distinctPairs.mpr ⟨hu, hw, hne⟩, ?_⟩)
      interval_cases r <;> simp [peetersGadgetVerts]
    have hadj_edge : ∀ {x y : ℕ}, x ≠ y → (x, y) ∈ (peetersReduction G).edges →
        ∀ (hx : x ∈ (peetersReduction G).vertices) (hy : y ∈ (peetersReduction G).vertices),
          (peetersReduction G).induced.Adj ⟨x, hx⟩ ⟨y, hy⟩ := fun hne he _ _ ↦
      Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inl he⟩
    let ψ : {v // v ∈ G.vertices} → EuclideanSpace ℂ (Fin 3) :=
      fun v ↦ φ ⟨peetersOrig v.1, hmem_orig v.2⟩
    have hψ_norm : ∀ v, ‖ψ v‖ = 1 := fun v ↦ hnorm _
    have hψ_dich : ∀ u v : {x // x ∈ G.vertices},
        inner ℂ (ψ u) (ψ v) = 0 ∨ ∃ α : ℂ, ψ v = α • ψ u := by
      intro u v
      by_cases huv : u.1 = v.1
      · right; refine ⟨1, ?_⟩; have : u = v := Subtype.ext huv; subst this; simp
      · have hpair : (u.1, v.1) ∈ distinctPairs G.vertices :=
          mem_distinctPairs.mpr ⟨u.2, v.2, huv⟩
        have hgedge : ∀ e ∈ peetersGadgetEdges u.1 v.1, e ∈ (peetersReduction G).edges :=
          fun e he ↦ List.mem_append_right _ (List.mem_flatMap.mpr ⟨(u.1, v.1), hpair, he⟩)
        let va : {x // x ∈ (peetersReduction G).vertices} :=
          ⟨peetersAux u.1 v.1 0, hmem_aux u.2 v.2 huv (by omega)⟩
        let vb : {x // x ∈ (peetersReduction G).vertices} :=
          ⟨peetersAux u.1 v.1 1, hmem_aux u.2 v.2 huv (by omega)⟩
        let vc : {x // x ∈ (peetersReduction G).vertices} :=
          ⟨peetersAux u.1 v.1 2, hmem_aux u.2 v.2 huv (by omega)⟩
        let vd : {x // x ∈ (peetersReduction G).vertices} :=
          ⟨peetersAux u.1 v.1 3, hmem_aux u.2 v.2 huv (by omega)⟩
        have hne_aux : ∀ r₁ r₂ : ℕ, r₁ ≠ r₂ → peetersAux u.1 v.1 r₁ ≠ peetersAux u.1 v.1 r₂ :=
          fun r₁ r₂ hne h ↦ hne (peetersAux_injective h).2.2
        exact peeters_gadget_dichotomy (hψ_norm u) (hψ_norm v) (hnorm va) (hnorm vb)
          (hnorm vc) (hnorm vd)
          (horth _ _ (hadj_edge (peetersOrig_ne_peetersAux _ _ _ _)
            (hgedge _ (by simp [peetersGadgetEdges])) _ _))
          (horth _ _ (hadj_edge (hne_aux 1 0 (by decide))
            (hgedge _ (by simp [peetersGadgetEdges])) _ _))
          (horth _ _ (hadj_edge (peetersOrig_ne_peetersAux _ _ _ _)
            (hgedge _ (by simp [peetersGadgetEdges])) _ _))
          (horth _ _ (hadj_edge (peetersOrig_ne_peetersAux _ _ _ _)
            (hgedge _ (by simp [peetersGadgetEdges])) _ _))
          (horth _ _ (hadj_edge (hne_aux 3 2 (by decide))
            (hgedge _ (by simp [peetersGadgetEdges])) _ _))
          (horth _ _ (hadj_edge (peetersOrig_ne_peetersAux _ _ _ _)
            (hgedge _ (by simp [peetersGadgetEdges])) _ _))
          (horth _ _ (hadj_edge (peetersOrig_ne_peetersAux _ _ _ _)
            (hgedge _ (by simp [peetersGadgetEdges])) _ _))
          (horth _ _ (hadj_edge (hne_aux 1 2 (by decide))
            (hgedge _ (by simp [peetersGadgetEdges])) _ _))
          (horth _ _ (hadj_edge (peetersOrig_ne_peetersAux _ _ _ _).symm
            (hgedge _ (by simp [peetersGadgetEdges])) _ _))
    -- Pick a maximal pairwise-orthogonal subset `S ⊆ {v // v ∈ G.vertices}`.
    let goodSets : Finset (Finset {x // x ∈ G.vertices}) :=
      Finset.univ.filter fun S : Finset {x // x ∈ G.vertices} ↦
        (S : Set {x // x ∈ G.vertices}).Pairwise (fun u v ↦ inner ℂ (ψ u) (ψ v) = 0)
    have hgood_ne : goodSets.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image goodSets Finset.card hgood_ne
    have hS_orth : (S : Set {x // x ∈ G.vertices}).Pairwise (fun u v ↦ inner ℂ (ψ u) (ψ v) = 0) :=
      (Finset.mem_filter.mp hS_mem).2
    have hS_card : S.card ≤ 3 := by
      have hO : Orthonormal ℂ (fun x : S ↦ ψ x.1) := by
        rw [orthonormal_iff_ite]
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        by_cases hab : a = b
        · subst hab; simp [inner_self_eq_norm_sq_to_K, hψ_norm]
        · have hne : (⟨a, ha⟩ : S) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
          simp only [hne, ↓reduceIte]; exact hS_orth ha hb hab
      have h := hO.linearIndependent.fintype_card_le_finrank
      simpa [Fintype.card_coe, finrank_euclideanSpace_fin] using h
    -- Every `u : {x // x ∈ G.vertices}` is non-orthogonal (hence collinear) to some `s ∈ S`.
    have hcov : ∀ u : {x // x ∈ G.vertices}, ∃ s ∈ S, inner ℂ (ψ s) (ψ u) ≠ 0 := by
      intro u
      by_contra hall
      push Not at hall
      have hu_not : u ∉ S := fun huS ↦ by
        have h0 := hall u huS
        rw [inner_self_eq_norm_sq_to_K, hψ_norm] at h0
        norm_num at h0
      have hins : insert u S ∈ goodSets := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · rw [← inner_conj_symm, hall b hb, map_zero]
        · exact hall a ha
        · exact hS_orth ha hb hab
      have hle := hS_max (insert u S) hins
      rw [Finset.card_insert_of_notMem hu_not] at hle
      omega
    -- Enumerate `S` as `Fin (Fintype.card S)` and assign each `u` the index of its matching `s`.
    have hS_card' : Fintype.card S ≤ 3 := by simpa [Fintype.card_coe] using hS_card
    let c : ℕ → ℕ := fun v ↦
      if hv : v ∈ G.vertices then
        let s := (hcov ⟨v, hv⟩).choose
        let hs := (hcov ⟨v, hv⟩).choose_spec.1
        (Fintype.equivFin S ⟨s, hs⟩).val
      else 0
    refine ⟨c, fun v hv ↦ ?_, fun u hu v hv huv hcol ↦ ?_⟩
    · simp only [c, hv, ↓reduceDIte]
      exact lt_of_lt_of_le (Fintype.equivFin S _).isLt hS_card'
    · simp only [c, hu, hv, ↓reduceDIte] at hcol
      set su := (hcov ⟨u, hu⟩).choose
      have hsu_mem : su ∈ S := (hcov ⟨u, hu⟩).choose_spec.1
      have hsu_ne : inner ℂ (ψ su) (ψ ⟨u, hu⟩) ≠ 0 := (hcov ⟨u, hu⟩).choose_spec.2
      set sv := (hcov ⟨v, hv⟩).choose
      have hsv_mem : sv ∈ S := (hcov ⟨v, hv⟩).choose_spec.1
      have hsv_ne : inner ℂ (ψ sv) (ψ ⟨v, hv⟩) ≠ 0 := (hcov ⟨v, hv⟩).choose_spec.2
      have hsub_eq : (⟨su, hsu_mem⟩ : S) = ⟨sv, hsv_mem⟩ :=
        (Fintype.equivFin S).injective (Fin.ext hcol)
      have hs_eq : su = sv := congrArg Subtype.val hsub_eq
      rcases hψ_dich su ⟨u, hu⟩ with h0 | ⟨α, hα⟩
      · exact hsu_ne h0
      rcases hψ_dich sv ⟨v, hv⟩ with h0 | ⟨β, hβ⟩
      · exact hsv_ne h0
      have hα_ne : α ≠ 0 := fun h0 ↦ by
        rw [h0, zero_smul] at hα; have := hψ_norm ⟨u, hu⟩; rw [hα, norm_zero] at this
        exact zero_ne_one this
      have hβ_ne : β ≠ 0 := fun h0 ↦ by
        rw [h0, zero_smul] at hβ; have := hψ_norm ⟨v, hv⟩; rw [hβ, norm_zero] at this
        exact zero_ne_one this
      have hGedge : (peetersReduction G).induced.Adj ⟨peetersOrig u, hmem_orig hu⟩
          ⟨peetersOrig v, hmem_orig hv⟩ := by
        rw [Graph.toSimpleGraph_adj] at huv
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
        refine ⟨peetersOrig_injective.ne huv.1, ?_⟩
        rcases huv.2 with h | h
        · exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨(u, v), h, rfl⟩))
        · exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨(v, u), h, rfl⟩))
      have huv_orth : inner ℂ (ψ ⟨u, hu⟩) (ψ ⟨v, hv⟩) = 0 := horth _ _ hGedge
      rw [hα, hβ, ← hs_eq, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
        hψ_norm su, RCLike.ofReal_one, one_pow, mul_one] at huv_orth
      rcases mul_eq_zero.mp huv_orth with h1 | h2
      · exact hα_ne ((map_eq_zero (starRingEnd ℂ)).mp h1)
      · exact hβ_ne h2
  · -- Converse: extend a 3-coloring of `G` to a 3-coloring of `peetersReduction G`.
    rw [mem_KColoring_iff]
    rintro ⟨c, hc_lt, hc_adj⟩
    -- Given two colors `a, b < 3`, define the 4 gadget vertex colors `f a b 0..3 < 3`.
    let other1 (a : ℕ) : ℕ := (a + 1) % 3
    let other2 (a : ℕ) : ℕ := (a + 2) % 3
    let third (a b : ℕ) : ℕ := (6 - a - b) % 3
    let gCol (u w r : ℕ) : ℕ :=
      if c u = c w then
        match r with
        | 0 => other1 (c u)
        | 1 => other2 (c u)
        | 2 => other1 (c u)
        | _ => other2 (c u)
      else
        match r with
        | 0 => third (c u) (c w)
        | 1 => c w
        | 2 => c u
        | _ => third (c u) (c w)
    let col : ℕ → ℕ := fun x ↦
      if x.unpair.1 = 0 then c x.unpair.2
      else gCol x.unpair.2.unpair.1.unpair.1 x.unpair.2.unpair.1.unpair.2 x.unpair.2.unpair.2
    have hcol_orig : ∀ v, col (peetersOrig v) = c v := fun v ↦ by simp [col, peetersOrig]
    have hcol_aux : ∀ u w r, col (peetersAux u w r) = gCol u w r := fun u w r ↦ by
      simp [col, peetersAux]
    have hlt_gCol : ∀ u w r, u ∈ G.vertices → w ∈ G.vertices → gCol u w r < 3 := by
      intro u w r hu hw
      have h1 := hc_lt u hu; have h2 := hc_lt w hw
      dsimp only [gCol, other1, other2, third]
      split_ifs <;> rcases r with _ | _ | _ | _ <;>
        first | exact Nat.mod_lt _ (by norm_num) | exact h1 | exact h2
    have hcol_lt : ∀ x ∈ (peetersReduction G).vertices, col x < 3 := by
      intro x hx
      simp only [peetersReduction, List.mem_append, List.mem_map, List.mem_flatMap] at hx
      rcases hx with ⟨v, hv, rfl⟩ | ⟨⟨u, w⟩, hpair, hr⟩
      · rw [hcol_orig]; exact hc_lt v hv
      · obtain ⟨hu, hw, _⟩ := mem_distinctPairs.mp hpair
        simp only [peetersGadgetVerts, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · rw [hcol_aux]; exact hlt_gCol u w 0 hu hw
        · rw [hcol_aux]; exact hlt_gCol u w 1 hu hw
        · rw [hcol_aux]; exact hlt_gCol u w 2 hu hw
        · rw [hcol_aux]; exact hlt_gCol u w 3 hu hw
    have hcol_edge : ∀ e ∈ (peetersReduction G).edges,
        e.1 ∈ (peetersReduction G).vertices → e.2 ∈ (peetersReduction G).vertices →
        e.1 ≠ e.2 → col e.1 ≠ col e.2 := by
      intro e he h1 h2 hne
      simp only [peetersReduction, List.mem_append, List.mem_map, List.mem_flatMap] at he
      rcases he with ⟨e₀, he₀, rfl⟩ | ⟨⟨u, w⟩, hpair, hge⟩
      · have hne₀ : e₀.1 ≠ e₀.2 := fun h ↦ hne (congrArg peetersOrig h)
        have hm1 : e₀.1 ∈ G.vertices := by
          simp only [peetersReduction, List.mem_append, List.mem_map, List.mem_flatMap] at h1
          rcases h1 with ⟨v, hv, hv'⟩ | ⟨p, _, hr⟩
          · exact (peetersOrig_injective hv') ▸ hv
          · simp only [peetersGadgetVerts, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with h | h | h | h <;> exact absurd h (peetersOrig_ne_peetersAux _ _ _ _)
        have hm2 : e₀.2 ∈ G.vertices := by
          simp only [peetersReduction, List.mem_append, List.mem_map, List.mem_flatMap] at h2
          rcases h2 with ⟨v, hv, hv'⟩ | ⟨p, _, hr⟩
          · exact (peetersOrig_injective hv') ▸ hv
          · simp only [peetersGadgetVerts, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with h | h | h | h <;> exact absurd h (peetersOrig_ne_peetersAux _ _ _ _)
        rw [hcol_orig, hcol_orig]
        exact hc_adj e₀.1 hm1 e₀.2 hm2 (Graph.toSimpleGraph_adj.mpr ⟨hne₀, Or.inl he₀⟩)
      · obtain ⟨hu, hw, _⟩ := mem_distinctPairs.mp hpair
        have hcu := hc_lt u hu
        have hcw := hc_lt w hw
        simp only [peetersGadgetEdges, List.mem_cons, List.not_mem_nil, or_false] at hge
        rcases hge with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [hcol_orig, hcol_aux, gCol, other1, other2, third] <;>
          split_ifs <;> omega
    have hC : (peetersReduction G).induced.Colorable 3 := by
      refine ⟨SimpleGraph.Coloring.mk (fun x ↦ ⟨col x.1, hcol_lt x.1 x.2⟩) fun {x y} hxy ↦ ?_⟩
      rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hxy
      intro heq
      have hval : col x.1 = col y.1 := congrArg Fin.val heq
      rcases hxy.2 with h | h
      · exact hcol_edge (x.1, y.1) h x.2 y.2 hxy.1 hval
      · exact hcol_edge (y.1, x.1) h y.2 x.2 hxy.1.symm hval.symm
    exact HasOrthogonalRep.of_colorable hC

/-- `peetersReduction` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_peetersReduction :
    ComputableInPolyTime peetersReduction encGraph encGraph := by
  have hpair : ComputableInPolyTime (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2)
      (encPair encNat encNat) encNat := binary_pair
  have horig : ComputableInPolyTime peetersOrig encNat encNat :=
    hpair.comp ((const 0).prod id')
  have haux : ∀ r : ℕ, ComputableInPolyTime (fun p : ℕ × ℕ ↦ peetersAux p.1 p.2 r)
      (encPair encNat encNat) encNat := fun r ↦
    hpair.comp ((const 1).prod (hpair.comp (hpair.prod (const r))))
  have hdp : ComputableInPolyTime distinctPairs (encList encNat)
      (encList (encPair encNat encNat)) := by
    unfold distinctPairs
    fun_prop
  have hgv : ComputableInPolyTime (fun p : ℕ × ℕ ↦ peetersGadgetVerts p.1 p.2)
      (encPair encNat encNat) (encList encNat) := by
    unfold peetersGadgetVerts
    have h0 := haux 0; have h1 := haux 1; have h2 := haux 2; have h3 := haux 3
    fun_prop
  have hge : ComputableInPolyTime (fun p : ℕ × ℕ ↦ peetersGadgetEdges p.1 p.2)
      (encPair encNat encNat) (encList (encPair encNat encNat)) := by
    unfold peetersGadgetEdges
    have h0 := haux 0; have h1 := haux 1; have h2 := haux 2; have h3 := haux 3
    fun_prop
  unfold peetersReduction
  fun_prop

/-- **Lemma**: deciding whether `ξ(G) ≤ 3` is NP-hard. -/
theorem orthogonalRankLe_three_npHard : NPHard encGraph (OrthogonalRankLe 3) :=
  ThreeColoring_npHard.trans
    ⟨peetersReduction, computableInPolyTime_peetersReduction,
      fun G ↦ (peetersReduction_mem_iff G).symm⟩

/-! ### 3. Suspension Reduction and General `k ≥ 3` -/

/-- `t`-fold suspension of a `Cslib.Complexity.Graph`: adds `t` universal vertices `Nat.pair 1 r`
(`r < t`) pairwise adjacent and adjacent to every declared vertex `Nat.pair 0 v` of `G`. -/
def suspensionReduction (t : ℕ) (G : Graph) : Graph :=
  let vs := G.vertices.map (fun v ↦ Nat.pair 0 v) ++ (List.range t).map (fun r ↦ Nat.pair 1 r)
  let es := G.edges.map (fun e ↦ (Nat.pair 0 e.1, Nat.pair 0 e.2)) ++
    (List.range t).flatMap (fun r ↦
      G.vertices.map (fun v ↦ (Nat.pair 1 r, Nat.pair 0 v)) ++
      (List.range r).map (fun r' ↦ (Nat.pair 1 r, Nat.pair 1 r')))
  ⟨vs, es⟩

/-- The induced simple graph of `suspensionReduction t G` is isomorphic to
`suspensionGraph G.induced t`. -/
private theorem suspensionReduction_iso (t : ℕ) (G : Graph) :
    Nonempty ((suspensionReduction t G).induced ≃g suspensionGraph G.induced t) := by
  classical
  have hmem_orig : ∀ {v}, v ∈ G.vertices → Nat.pair 0 v ∈ (suspensionReduction t G).vertices :=
    fun {v} hv ↦ List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hmem_univ : ∀ {r}, r < t → Nat.pair 1 r ∈ (suspensionReduction t G).vertices :=
    fun {r} hr ↦ List.mem_append_right _ (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩)
  let toFun : {x // x ∈ (suspensionReduction t G).vertices} →
      {v // v ∈ G.vertices} ⊕ Fin t := fun ⟨x, hx⟩ ↦
    if h0 : x.unpair.1 = 0 then
      Sum.inl ⟨x.unpair.2, by
        simp only [suspensionReduction, List.mem_append, List.mem_map, List.mem_range] at hx
        rcases hx with ⟨v, hv, rfl⟩ | ⟨r, _, rfl⟩
        · simpa using hv
        · simp at h0⟩
    else
      Sum.inr ⟨x.unpair.2, by
        simp only [suspensionReduction, List.mem_append, List.mem_map, List.mem_range] at hx
        rcases hx with ⟨v, _, rfl⟩ | ⟨r, hr, rfl⟩
        · simp at h0
        · simpa using hr⟩
  let invFun : ({v // v ∈ G.vertices} ⊕ Fin t) →
      {x // x ∈ (suspensionReduction t G).vertices}
    | Sum.inl v => ⟨Nat.pair 0 v.1, hmem_orig v.2⟩
    | Sum.inr r => ⟨Nat.pair 1 r.1, hmem_univ r.2⟩
  let e : {x // x ∈ (suspensionReduction t G).vertices} ≃ ({v // v ∈ G.vertices} ⊕ Fin t) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun ⟨x, hx⟩ ↦ by
        simp only [suspensionReduction, List.mem_append, List.mem_map, List.mem_range] at hx
        rcases hx with ⟨v, hv, rfl⟩ | ⟨r, hr, rfl⟩ <;> simp [toFun, invFun]
      right_inv := fun x ↦ by cases x <;> simp [toFun, invFun] }
  refine ⟨SimpleGraph.Iso.symm
    { toEquiv := e.symm, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  cases a with
  | inl u =>
    cases b with
    | inl v =>
      change (suspensionReduction t G).induced.Adj (invFun (Sum.inl u)) (invFun (Sum.inl v)) ↔
        (suspensionGraph G.induced t).Adj (Sum.inl u) (Sum.inl v)
      simp only [invFun, Graph.induced_adj, Graph.toSimpleGraph_adj, suspensionGraph,
        suspensionReduction, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
      have hne : Nat.pair 0 u.1 ≠ Nat.pair 0 v.1 ↔ u.1 ≠ v.1 := by
        constructor
        · intro h h1; exact h (congrArg (Nat.pair 0) h1)
        · intro h h1; exact h (by simpa using congrArg (fun n ↦ n.unpair.2) h1)
      have hno1 : ∀ x y : ℕ, ¬ (∃ r < t, (∃ v' ∈ G.vertices, (Nat.pair 1 r, Nat.pair 0 v') =
          (Nat.pair 0 x, Nat.pair 0 y)) ∨
          ∃ r' < r, (Nat.pair 1 r, Nat.pair 1 r') = (Nat.pair 0 x, Nat.pair 0 y)) := by
        rintro x y ⟨r, _, ⟨v', _, h⟩ | ⟨r', _, h⟩⟩ <;>
          exact absurd (congrArg (fun p : ℕ × ℕ ↦ p.1.unpair.1) h) (by simp)
      rw [hne]
      refine and_congr_right fun _ ↦ ?_
      constructor
      · rintro ((⟨p, hp, hp'⟩ | h) | (⟨p, hp, hp'⟩ | h))
        · have h1 : p.1 = u.1 := by simpa using congrArg (fun q : ℕ × ℕ ↦ q.1.unpair.2) hp'
          have h2 : p.2 = v.1 := by simpa using congrArg (fun q : ℕ × ℕ ↦ q.2.unpair.2) hp'
          exact Or.inl (by rwa [← h1, ← h2])
        · exact (hno1 _ _ h).elim
        · have h1 : p.1 = v.1 := by simpa using congrArg (fun q : ℕ × ℕ ↦ q.1.unpair.2) hp'
          have h2 : p.2 = u.1 := by simpa using congrArg (fun q : ℕ × ℕ ↦ q.2.unpair.2) hp'
          exact Or.inr (by rwa [← h1, ← h2])
        · exact (hno1 _ _ h).elim
      · rintro (h | h)
        · exact Or.inl (Or.inl ⟨(u.1, v.1), h, rfl⟩)
        · exact Or.inr (Or.inl ⟨(v.1, u.1), h, rfl⟩)
    | inr r =>
      simp only [e, Equiv.coe_fn_symm_mk, invFun, Graph.induced_adj, Graph.toSimpleGraph_adj,
        suspensionGraph, iff_true]
      refine ⟨fun h ↦ by simpa using congrArg (fun n ↦ n.unpair.1) h, Or.inr ?_⟩
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨r.1, List.mem_range.mpr r.2,
        List.mem_append_left _ (List.mem_map.mpr ⟨u.1, u.2, rfl⟩)⟩)
  | inr r =>
    cases b with
    | inl v =>
      simp only [e, Equiv.coe_fn_symm_mk, invFun, Graph.induced_adj, Graph.toSimpleGraph_adj,
        suspensionGraph, iff_true]
      refine ⟨fun h ↦ by simpa using congrArg (fun n ↦ n.unpair.1) h, Or.inl ?_⟩
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨r.1, List.mem_range.mpr r.2,
        List.mem_append_left _ (List.mem_map.mpr ⟨v.1, v.2, rfl⟩)⟩)
    | inr s =>
      simp only [e, Equiv.coe_fn_symm_mk, invFun, Graph.induced_adj, Graph.toSimpleGraph_adj,
        suspensionGraph]
      constructor
      · intro ⟨hne, _⟩ hEq; exact hne (congrArg (fun x : Fin t ↦ Nat.pair 1 x.1) hEq)
      · intro hne
        refine ⟨fun h ↦ hne (Fin.ext (by simpa using congrArg (fun n ↦ n.unpair.2) h)), ?_⟩
        rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
        · exact Or.inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s.1, List.mem_range.mpr s.2,
            List.mem_append_right _ (List.mem_map.mpr ⟨r.1, List.mem_range.mpr hlt, rfl⟩)⟩))
        · exact Or.inl (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r.1, List.mem_range.mpr r.2,
            List.mem_append_right _ (List.mem_map.mpr ⟨s.1, List.mem_range.mpr hgt, rfl⟩)⟩))

/-- Correctness of `suspensionReduction`: `ξ(∇^t G) ≤ 3 + t ↔ ξ(G) ≤ 3`. -/
theorem suspensionReduction_mem_iff (t : ℕ) (G : Graph) :
    suspensionReduction t G ∈ OrthogonalRankLe (3 + t) ↔ G ∈ OrthogonalRankLe 3 := by
  rw [mem_orthogonalRankLe_iff, mem_orthogonalRankLe_iff]
  obtain ⟨e⟩ := suspensionReduction_iso t G
  rw [Iso.orthogonalRank_eq e, orthogonalRank_suspensionGraph]
  omega

/-- `suspensionReduction t` is computable in polynomial time for every fixed `t`. -/
@[fun_prop]
theorem computableInPolyTime_suspensionReduction (t : ℕ) :
    ComputableInPolyTime (suspensionReduction t) encGraph encGraph := by
  have hpair : ComputableInPolyTime (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2)
      (encPair encNat encNat) encNat := binary_pair
  have hU : ComputableInPolyTime (fun r : ℕ ↦ Nat.pair 1 r) encUnary encNat :=
    binary_pair' (const 1) unary_to_binary
  have hO : ComputableInPolyTime (fun v : ℕ ↦ Nat.pair 0 v) encNat encNat :=
    hpair.comp ((const 0).prod id')
  have hvs : ComputableInPolyTime
      (fun G : Graph ↦ G.vertices.map (fun v ↦ Nat.pair 0 v) ++
        (List.range t).map (fun r ↦ Nat.pair 1 r))
      encGraph (encList encNat) := by fun_prop
  have hes : ComputableInPolyTime
      (fun G : Graph ↦ G.edges.map (fun e ↦ (Nat.pair 0 e.1, Nat.pair 0 e.2)) ++
        (List.range t).flatMap (fun r ↦
          G.vertices.map (fun v ↦ (Nat.pair 1 r, Nat.pair 0 v)) ++
          (List.range r).map (fun r' ↦ (Nat.pair 1 r, Nat.pair 1 r'))))
      encGraph (encList (encPair encNat encNat)) := by fun_prop
  unfold suspensionReduction
  fun_prop

/-- **Theorem**: for every integer `k ≥ 3`, deciding whether `ξ(G) ≤ k` is
NP-hard. -/
theorem orthogonalRankLe_npHard {k : ℕ} (hk : 3 ≤ k) :
    NPHard encGraph (OrthogonalRankLe k) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 3 + t := ⟨k - 3, by omega⟩
  exact orthogonalRankLe_three_npHard.trans
    ⟨suspensionReduction t, computableInPolyTime_suspensionReduction t,
      fun G ↦ (suspensionReduction_mem_iff t G).symm⟩

end CslibFrontier.Computability.Complexity.Problems.Graph
