/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CslibFrontier Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.AffinePlane
public import CslibFrontier.Foundations.Combinatorics.Expander.Connected
public import CslibFrontier.Foundations.Combinatorics.Expander.Existence
public import CslibFrontier.Foundations.Combinatorics.Expander.IteratedProd
public import CslibFrontier.Foundations.Combinatorics.Expander.LowerBound
public import CslibFrontier.Foundations.Combinatorics.Expander.Spectrum
public import CslibFrontier.Foundations.Combinatorics.Expander.Tensor
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Derandomized squaring of graph rotation maps and spectral gap amplification

Given a `D`-regular undirected multigraph `G` on vertex set `V` (presented by its involutive
rotation map `G.rot : V × D → V × D`) and an auxiliary `E`-regular multigraph `H` on the edge-label
set `D`, the **derandomized square** `G.derandomizedSquare H` is a `(D × E)`-regular multigraph on
the *same* vertex set `V`. From a vertex `v` along label `(k₁, i₁) : D × E`, its rotation map
follows edge `k₁` of `G` to `(w, k₂) = G.rot (v, k₁)`, takes step `i₁` of `H` to
`(k₃, i₂) = H.rot (k₂, i₁)`, and follows edge `k₃` of `G` to `(u, k₄) = G.rot (w, k₃)`, returning
`(u, (k₄, i₂))`. Unlike ordinary graph squaring `G ^ 2` (degree `|D|²`) and the zig-zag product
`G ⓩ H` (vertex set `V × D`), derandomized squaring preserves the vertex set `V` while multiplying
the degree by `|E|` rather than squaring it.

On the lifted dart space `V × D → ℝ`, the normalized random-walk transition operator factors as
`W_{G ⓢ H} = P ∘ₗ Ã ∘ₗ B̃ ∘ₗ Ã ∘ₗ L`, where `L` lifts vertex functions along `Prod.fst`, `Ã` is the
dart-reversal involution of `G`, `B̃ = I ⊗ W_H` is the walk of `H` on each vertex cloud `{w} × D`,
and `P` averages over incident darts (`walk_derandomizedSquare`). Splitting the lifted function
`p ↦ f (G.neighbor p.1 p.2)` orthogonally into its fiber averages `G.walk f` and its fiber-centered
remainder yields the exact quadratic-form identity (`expect_mul_walk_derandomizedSquare_decompose`)
and the operator-norm spectral gap amplification inequality
(`spectralExpansion_derandomizedSquare_le`, `norm_orthogonalWalk_derandomizedSquare_le`):

`λ(G ⓢ H) ≤ 1 - (1 - λ(G)²) (1 - λ(H))`.

This bound is sharp at both extremes: taking `H = complete D` (`λ(H) = 0`) recovers exact squaring
with `λ(G ⓢ K_D) = λ(G)²`, while taking `H = loops D E` (`λ(H) = 1`) produces pure self-loops.
Iterating derandomized squaring `ℓ` times with auxiliary expanders on `IteratedProd D E k` keeps
the vertex set fixed at `V`, grows the degree only multiplicatively as `|D| · |E|^ℓ` (using
`O(ℓ log |E|)` label bits), preserves connected components via rotation-map homomorphisms, and
amplifies the spectral gap geometrically to a constant in `O(log |V|)` steps—yielding both
logarithmic-length walk connectivity
(`reachable_iff_exists_neighbor_pow_iteratedDerandomizedSquare`) and single-edge connectivity
(`reachable_iff_exists_neighbor_iteratedDerandomizedSquare`).

## Main definitions

* `Cslib.RotationMap.derandomizedSquareRot`: the involutive rotation function of the derandomized
  square.
* `Cslib.RotationMap.derandomizedSquare`: the derandomized square `G ⓢ H` on `V` with labels
  `D × E`.
* `Cslib.RotationMap.fiberExpect`: the linear map averaging a dart function over incident darts at
  each vertex.
* `Cslib.RotationMap.Hom.derandomizedSquare`: functorial action of derandomized squaring on
  rotation-map homomorphisms.
* `Cslib.RotationMap.iteratedDerandomizedSquare`: `ℓ`-fold iterated derandomized squaring on the
  fixed vertex set `V` with labels `IteratedProd D E ℓ`.
* `Cslib.RotationMap.ExpanderFamily.pow`: constant powering of an expander family.
* `Cslib.RotationMap.flipOnZero`: concrete lazy two-vertex rotation map used to witness strict
  spectral gap amplification.

## Main results

* `Cslib.RotationMap.walk_derandomizedSquare`: exact operator factorization of the random-walk
  operator of `G ⓢ H`.
* `Cslib.RotationMap.expect_mul_walk_derandomizedSquare_decompose`: orthogonal fiber decomposition
  of the walk bilinear form of `G ⓢ H`.
* `Cslib.RotationMap.expect_mul_walk_derandomizedSquare_nonneg`: positive semidefiniteness of `H`
  transfers to `G ⓢ H` regardless of `G`.
* `Cslib.RotationMap.spectralExpansion_derandomizedSquare_le`,
  `Cslib.RotationMap.one_sub_spectralExpansion_derandomizedSquare`,
  `Cslib.RotationMap.norm_orthogonalWalk_derandomizedSquare_le`,
  `Cslib.RotationMap.abs_orthogonalWalk_derandomizedSquare_eigenvalues_le`:
  the spectral gap amplification inequality `λ(G ⓢ H) ≤ 1 - (1 - λ(G)²) (1 - λ(H))` in
  spectral-expansion, operator-norm, and eigenvalue forms.
* `Cslib.RotationMap.spectralExpansion_derandomizedSquare_complete`,
  `Cslib.RotationMap.spectralExpansion_derandomizedSquare_loops`: exact boundary values showing
  sharpness at `λ(H) = 0` and `λ(H) = 1`.
* `Cslib.RotationMap.min_le_one_sub_spectralExpansion_derandomizedSquare`,
  `Cslib.RotationMap.min_pow_le_one_sub_spectralExpansion_iteratedDerandomizedSquare`,
  `Cslib.RotationMap.spectralExpansion_iteratedDerandomizedSquare_add_le`:
  geometric gap amplification and rapid post-threshold spectral contraction.
* `Cslib.RotationMap.reachable_iff_exists_neighbor_pow_iteratedDerandomizedSquare`,
  `Cslib.RotationMap.reachable_iff_exists_neighbor_pow_clog_iteratedDerandomizedSquare`,
  `Cslib.RotationMap.reachable_iff_exists_neighbor_iteratedDerandomizedSquare`:
  undirected connectivity characterized by logarithmic-length walks (with explicit `O(log |V|)`
  depth and walk length) and by single edges under iterated derandomized squaring.
* `Cslib.RotationMap.exists_expanderFamily_le`,
  `Cslib.RotationMap.reachable_iff_exists_neighbor_pow_quarterExpanderFamily`: existence of
  constant-degree expander families with arbitrarily small positive spectral expansion and
  unconditional end-to-end instantiation of logarithmic-depth connectivity.
* `Cslib.RotationMap.spectralExpansion_flipOnZero_derandomizedSquare_affinePlane_lt`: concrete
  finite-field witness of strict spectral gap amplification.
-/

@[expose] public section

namespace Cslib.RotationMap

open Finset
open Fintype (expect_comp_fst expect_add_sq_of_expect_fiber_eq_zero)
open scoped BigOperators

universe u

section DerandomizedSquare

variable {V W D E : Type*}

/-- Execute one rotation of the derandomized square: take a step in `G`, take a step in `H` on the
arrival label, and take a second step in `G`, recording the return labels of the second `G`-step
and the `H`-step. -/
def derandomizedSquareRot (rotate : V × D → V × D) (cloud : D × E → D × E)
    (p : V × (D × E)) : V × (D × E) :=
  let a := rotate (p.1, p.2.1)
  let b := cloud (a.2, p.2.2)
  let c := rotate (a.1, b.1)
  (c.1, (c.2, b.2))

/-- The derandomized-square rotation of two involutions is an involution. -/
theorem derandomizedSquareRot_involutive {rotate : V × D → V × D} {cloud : D × E → D × E}
    (hG : Function.Involutive rotate) (hH : Function.Involutive cloud) :
    Function.Involutive (derandomizedSquareRot rotate cloud) := by
  intro p
  dsimp only [derandomizedSquareRot]
  rw [hG, hH, hG]

variable (G : RotationMap V D) (H : RotationMap D E)

/-- The **derandomized square** `G ⓢ H` of a `D`-regular multigraph `G` on `V` with an `E`-regular
auxiliary multigraph `H` on the edge-label type `D`. Its vertex set remains `V` and its edge-label
type is `D × E`. -/
@[reducible]
def derandomizedSquare : RotationMap V (D × E) where
  rot := derandomizedSquareRot G.rot H.rot
  rot_involutive := derandomizedSquareRot_involutive G.rot_involutive H.rot_involutive

/-- The rotation map of `G.derandomizedSquare H` explicitly expanded in terms of `G.rot` and
`H.rot`. -/
@[simp]
theorem rot_derandomizedSquare (v : V) (k : D) (i : E) :
    (G.derandomizedSquare H).rot (v, (k, i)) =
      ((G.rot ((G.rot (v, k)).1, (H.rot ((G.rot (v, k)).2, i)).1)).1,
        ((G.rot ((G.rot (v, k)).1, (H.rot ((G.rot (v, k)).2, i)).1)).2,
          (H.rot ((G.rot (v, k)).2, i)).2)) :=
  rfl

/-- The `(k, i)`-neighbor of `v` in `G.derandomizedSquare H`: step along `k` in `G` to `(w, k')`,
move `k'` along `i` in `H` to `k''`, and step from `w` along `k''` in `G`. -/
theorem neighbor_derandomizedSquare (v : V) (p : D × E) :
    (G.derandomizedSquare H).neighbor v p =
      G.neighbor (G.rot (v, p.1)).1 (H.neighbor (G.rot (v, p.1)).2 p.2) :=
  rfl

/-- Every edge of `G.derandomizedSquare H` connects two vertices at distance at most two in `G`, so
every neighbor in `G.derandomizedSquare H` is reachable in `G`. -/
theorem reachable_neighbor_derandomizedSquare (v : V) (p : D × E) :
    G.toSimpleGraph.Reachable v ((G.derandomizedSquare H).neighbor v p) :=
  (G.reachable_neighbor v p.1).trans
    (G.reachable_neighbor (G.rot (v, p.1)).1 (H.neighbor (G.rot (v, p.1)).2 p.2))

/-- A homomorphism of `D`-regular rotation maps induces a homomorphism of their derandomized squares
with the same auxiliary graph `H`, preserving the underlying vertex map. -/
def Hom.derandomizedSquare {G : RotationMap V D} {G' : RotationMap W D} (φ : Hom G G')
    (H : RotationMap D E) : Hom (G.derandomizedSquare H) (G'.derandomizedSquare H) where
  toFun := φ
  rot_map' v p := by
    obtain ⟨k, i⟩ := p
    change (G'.derandomizedSquare H).rot (φ v, (k, i)) = _
    rw [rot_derandomizedSquare, rot_derandomizedSquare, φ.rot_map]
    simp only [Prod.map_fst, Prod.map_snd, id_eq]
    rw [φ.rot_map]
    rfl

/-- The homomorphism of derandomized squares acts by the same map on vertices. -/
@[simp]
theorem Hom.derandomizedSquare_apply {G : RotationMap V D} {G' : RotationMap W D} (φ : Hom G G')
    (H : RotationMap D E) (v : V) : φ.derandomizedSquare H v = φ v :=
  rfl

end DerandomizedSquare

section WalkOperator

variable {V D E : Type*}

/-- The linear averaging map from functions on darts `V × D` to functions on vertices `V`, sending
`g` to `v ↦ 𝔼 k, g (v, k)`. -/
noncomputable def fiberExpect (V D : Type*) [Fintype D] : (V × D → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun g v := 𝔼 k, g (v, k)
  map_add' _ _ := funext fun _ ↦ expect_add_distrib _ _ _
  map_smul' c _ := funext fun _ ↦ (smul_expect c _ _).symm

/-- Applying `fiberExpect` averages over the second coordinate. -/
@[simp]
theorem fiberExpect_apply [Fintype D] (g : V × D → ℝ) (v : V) :
    fiberExpect V D g v = 𝔼 k, g (v, k) :=
  rfl

variable [Fintype D] [Fintype E] (G : RotationMap V D) (H : RotationMap D E)

/-- Pointwise formula for the walk operator of `G.derandomizedSquare H`. -/
theorem walk_derandomizedSquare_apply (f : V → ℝ) (v : V) :
    (G.derandomizedSquare H).walk f v =
      𝔼 k, 𝔼 i, f (G.neighbor (G.rot (v, k)).1 (H.neighbor (G.rot (v, k)).2 i)) := by
  rw [walk_apply, Fintype.expect_prod_type]
  rfl

/-- **Operator factorization of the derandomized square**: its normalized walk operator factors as
`P ∘ₗ Ã ∘ₗ B̃ ∘ₗ Ã ∘ₗ L`, where `L` lifts functions from `V` to `V × D`, `Ã` permutes darts by
`G.rot`, `B̃ = I ⊗ W_H` is the walk of `H` on each vertex fiber `{w} × D`, and `P = fiberExpect V D`
averages over incident darts. -/
theorem walk_derandomizedSquare :
    (G.derandomizedSquare H).walk =
      fiberExpect V D ∘ₗ LinearMap.funLeft ℝ ℝ G.rot ∘ₗ
        ((loops V Unit).tensor H).walk ∘ₗ LinearMap.funLeft ℝ ℝ G.rot ∘ₗ
        LinearMap.funLeft ℝ ℝ Prod.fst :=
  LinearMap.ext fun f ↦ funext fun v ↦ by
    rw [walk_derandomizedSquare_apply]
    simp only [LinearMap.comp_apply, fiberExpect_apply, LinearMap.funLeft_apply]
    refine expect_congr rfl fun k _ ↦ ?_
    rw [walk_loops_tensor_apply, walk_apply]
    rfl

variable [Fintype V]

/-- Lifting the bilinear form of `G.derandomizedSquare H` to the dart space `V × D`:
`𝔼 v, h v * (G ⓢ H).walk f v = 𝔼 p, h (G.neighbor p.1 p.2) * (I ⊗ W_H) (f ∘ G.neighbor) p`. -/
theorem expect_mul_walk_derandomizedSquare (h f : V → ℝ) :
    𝔼 v, h v * (G.derandomizedSquare H).walk f v =
      𝔼 p : V × D, h (G.neighbor p.1 p.2) *
        ((loops V Unit).tensor H).walk (fun q ↦ f (G.neighbor q.1 q.2)) p := by
  have h1 :
      𝔼 v, h v * (G.derandomizedSquare H).walk f v =
        𝔼 p : V × D, h p.1 *
          𝔼 i : E, f (G.neighbor (G.rot p).1 (H.neighbor (G.rot p).2 i)) := by
    rw [Fintype.expect_prod_type]
    refine expect_congr rfl fun v _ ↦ ?_
    rw [walk_derandomizedSquare_apply, mul_expect]
  rw [h1, ← G.expect_comp_rot]
  refine expect_congr rfl fun p _ ↦ ?_
  rw [G.rot_rot, walk_loops_tensor_apply, walk_apply]
  rfl

omit [Fintype V] in
/-- Averaging `f (G.neighbor v k) - G.walk f v` over `k : D` gives `0`. -/
private theorem expect_neighbor_sub_walk [Nonempty D] (f : V → ℝ) (v : V) :
    𝔼 k : D, (f (G.neighbor v k) - G.walk f v) = 0 := by
  rw [expect_sub_distrib, Fintype.expect_const, walk_apply, sub_self]

/-- **Orthogonal fiber decomposition of the bilinear form of `G ⓢ H`**:
splitting `p ↦ f (G.neighbor p.1 p.2)` into its fiber average `G.walk f` and its fiber-centered
remainder `p ↦ f (G.neighbor p.1 p.2) - G.walk f p.1` separates the bilinear form into the
ordinary two-step term `𝔼 v, G.walk h v * G.walk f v` plus the auxiliary-walk term on the
fiber-centered remainders. -/
theorem expect_mul_walk_derandomizedSquare_decompose [Nonempty D] [Nonempty E] (h f : V → ℝ) :
    𝔼 v, h v * (G.derandomizedSquare H).walk f v =
      (𝔼 v, G.walk h v * G.walk f v) +
        𝔼 p : V × D, (h (G.neighbor p.1 p.2) - G.walk h p.1) *
          ((loops V Unit).tensor H).walk (fun q ↦ f (G.neighbor q.1 q.2) - G.walk f q.1) p := by
  rw [G.expect_mul_walk_derandomizedSquare H h f]
  set h₂ : V × D → ℝ := fun p ↦ h (G.neighbor p.1 p.2) - G.walk h p.1
  set f₂ : V × D → ℝ := fun p ↦ f (G.neighbor p.1 p.2) - G.walk f p.1
  have hh₂ : ∀ v, 𝔼 k, h₂ (v, k) = 0 := G.expect_neighbor_sub_walk h
  have hf₂ : ∀ v, 𝔼 k, f₂ (v, k) = 0 := G.expect_neighbor_sub_walk f
  have hB :
      ((loops V Unit).tensor H).walk (fun q ↦ f (G.neighbor q.1 q.2)) =
        fun p ↦ G.walk f p.1 + ((loops V Unit).tensor H).walk f₂ p := by
    have hsplit : (fun q : V × D ↦ f (G.neighbor q.1 q.2)) = fun q ↦ G.walk f q.1 + f₂ q :=
      funext fun q ↦ by simp only [f₂]; ring
    rw [hsplit, H.walk_loops_tensor_add]
  have hBf₂ : ∀ v, 𝔼 k, ((loops V Unit).tensor H).walk f₂ (v, k) = 0 :=
    H.expect_walk_loops_tensor_eq_zero hf₂
  rw [hB]
  have hexpand (p : V × D) :
      h (G.neighbor p.1 p.2) * (G.walk f p.1 + ((loops V Unit).tensor H).walk f₂ p) =
        G.walk h p.1 * G.walk f p.1 +
          G.walk h p.1 * ((loops V Unit).tensor H).walk f₂ p +
          h₂ p * G.walk f p.1 +
          h₂ p * ((loops V Unit).tensor H).walk f₂ p := by
    simp only [h₂]
    ring
  simp only [hexpand, expect_add_distrib]
  have hcross₁ : 𝔼 p : V × D, G.walk h p.1 * ((loops V Unit).tensor H).walk f₂ p = 0 := by
    rw [Fintype.expect_prod_type]
    simp only [← mul_expect, hBf₂, mul_zero, expect_const_zero]
  have hcross₂ : 𝔼 p : V × D, h₂ p * G.walk f p.1 = 0 := by
    rw [Fintype.expect_prod_type]
    simp only [← expect_mul, hh₂, zero_mul, expect_const_zero]
  rw [hcross₁, hcross₂, add_zero, add_zero, expect_comp_fst (fun v ↦ G.walk h v * G.walk f v)]

/-- **Positive semidefiniteness inheritance**: if the walk operator of `H` is positive semidefinite,
then the walk operator of `G.derandomizedSquare H` is positive semidefinite as well, regardless of
whether `G` has negative eigenvalues. -/
theorem expect_mul_walk_derandomizedSquare_nonneg
    (hH : ∀ g : D → ℝ, 0 ≤ 𝔼 k, g k * H.walk g k) (f : V → ℝ) :
    0 ≤ 𝔼 v, f v * (G.derandomizedSquare H).walk f v := by
  rcases isEmpty_or_nonempty D with hD | hD
  · simp [walk_apply]
  rcases isEmpty_or_nonempty E with hE | hE
  · simp [walk_apply]
  rw [G.expect_mul_walk_derandomizedSquare_decompose H f f]
  refine add_nonneg (expect_nonneg fun v _ ↦ mul_self_nonneg _) ?_
  rw [Fintype.expect_prod_type]
  refine expect_nonneg fun v _ ↦ ?_
  simpa only [walk_loops_tensor_apply] using hH (fun k ↦ f (G.neighbor v k) - G.walk f v)

end WalkOperator

section SpectralGapAmplification

variable {V D E : Type*} [Fintype V] [Fintype D] [Fintype E]
variable (G : RotationMap V D) (H : RotationMap D E)

/-- Triangle inequality for the uniform average: `|𝔼 v, g v| ≤ 𝔼 v, |g v|`. -/
private theorem abs_expect_le_expect_abs {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    |𝔼 i, g i| ≤ 𝔼 i, |g i| := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-- Energy decomposition along the fibers of `G`: the second moment of the fiber-centered remainder
`f (G.neighbor p.1 p.2) - G.walk f p.1` equals `𝔼 v, f v ^ 2 - 𝔼 v, G.walk f v ^ 2`. -/
private theorem expect_neighbor_sub_walk_sq [Nonempty D] (f : V → ℝ) :
    𝔼 p : V × D, (f (G.neighbor p.1 p.2) - G.walk f p.1) ^ 2 =
      (𝔼 v, f v ^ 2) - 𝔼 v, G.walk f v ^ 2 := by
  have hnorm : 𝔼 p : V × D, f (G.neighbor p.1 p.2) ^ 2 = 𝔼 v, f v ^ 2 := by
    change 𝔼 p : V × D, f (G.rot p).1 ^ 2 = 𝔼 v, f v ^ 2
    rw [G.expect_comp_rot (fun p ↦ f p.1 ^ 2), expect_comp_fst (fun v ↦ f v ^ 2)]
  have hpyth :
      𝔼 p : V × D, f (G.neighbor p.1 p.2) ^ 2 =
        (𝔼 v, G.walk f v ^ 2) + 𝔼 p : V × D, (f (G.neighbor p.1 p.2) - G.walk f p.1) ^ 2 := by
    have hsplit :
        𝔼 p : V × D, f (G.neighbor p.1 p.2) ^ 2 =
          𝔼 p : V × D, (G.walk f p.1 + (f (G.neighbor p.1 p.2) - G.walk f p.1)) ^ 2 :=
      expect_congr rfl fun p _ ↦ by ring
    rw [hsplit, expect_add_sq_of_expect_fiber_eq_zero (G.walk f) (G.expect_neighbor_sub_walk f),
      expect_comp_fst (fun v ↦ G.walk f v ^ 2)]
  linarith

/-- **Spectral gap amplification for derandomized squaring**:
`λ(G ⓢ H) ≤ 1 - (1 - λ(G)²) (1 - λ(H))`. -/
theorem spectralExpansion_derandomizedSquare_le :
    (G.derandomizedSquare H).spectralExpansion ≤
      1 - (1 - G.spectralExpansion ^ 2) * (1 - H.spectralExpansion) := by
  have hG0 := G.spectralExpansion_nonneg
  have hG1 := G.spectralExpansion_le_one
  have hH0 := H.spectralExpansion_nonneg
  have hH1 := H.spectralExpansion_le_one
  have hc : 0 ≤ 1 - (1 - G.spectralExpansion ^ 2) * (1 - H.spectralExpansion) := by nlinarith
  refine spectralExpansion_le_of_abs_expect_mul_walk_le hc fun f hf ↦ ?_
  rcases isEmpty_or_nonempty D with hD | hD
  · have hzero : (G.derandomizedSquare H).walk f = 0 := funext fun v ↦ by simp [walk_apply]
    rw [hzero]
    simp only [Pi.zero_apply, mul_zero, expect_const_zero, abs_zero]
    exact mul_nonneg hc (expect_nonneg fun v _ ↦ sq_nonneg (f v))
  rcases isEmpty_or_nonempty E with hE | hE
  · have hzero : (G.derandomizedSquare H).walk f = 0 := funext fun v ↦ by simp [walk_apply]
    rw [hzero]
    simp only [Pi.zero_apply, mul_zero, expect_const_zero, abs_zero]
    exact mul_nonneg hc (expect_nonneg fun v _ ↦ sq_nonneg (f v))
  rw [G.expect_mul_walk_derandomizedSquare_decompose H f f]
  set X : ℝ := 𝔼 v, f v ^ 2
  set Y : ℝ := 𝔼 v, G.walk f v ^ 2
  set f₂ : V × D → ℝ := fun p ↦ f (G.neighbor p.1 p.2) - G.walk f p.1
  set Z : ℝ := 𝔼 p : V × D, f₂ p * ((loops V Unit).tensor H).walk f₂ p
  have hX0 : 0 ≤ X := expect_nonneg fun v _ ↦ sq_nonneg (f v)
  have hY0 : 0 ≤ Y := expect_nonneg fun v _ ↦ sq_nonneg (G.walk f v)
  have hYle : Y ≤ G.spectralExpansion ^ 2 * X := G.expect_walk_sq_le_spectralExpansion_sq_mul hf
  have hYY : 𝔼 v, G.walk f v * G.walk f v = Y := expect_congr rfl fun v _ ↦ (sq (G.walk f v)).symm
  have hZabs : |Z| ≤ H.spectralExpansion * (X - Y) := by
    calc |Z|
        = |𝔼 v, 𝔼 k, f₂ (v, k) * H.walk (fun k' ↦ f₂ (v, k')) k| := by
          simp only [Z, Fintype.expect_prod_type, walk_loops_tensor_apply]
      _ ≤ 𝔼 v, |𝔼 k, f₂ (v, k) * H.walk (fun k' ↦ f₂ (v, k')) k| := abs_expect_le_expect_abs _
      _ ≤ 𝔼 v, H.spectralExpansion * 𝔼 k, f₂ (v, k) ^ 2 :=
          expect_le_expect fun v _ ↦ H.abs_expect_mul_walk_le (G.expect_neighbor_sub_walk f v)
      _ = H.spectralExpansion * 𝔼 p : V × D, f₂ p ^ 2 := by
          rw [← mul_expect, ← Fintype.expect_prod_type (fun p : V × D ↦ f₂ p ^ 2)]
      _ = H.spectralExpansion * (X - Y) := by rw [G.expect_neighbor_sub_walk_sq f]
  rw [hYY]
  have hZle := (abs_le.1 hZabs).2
  have hZge := (abs_le.1 hZabs).1
  have hterm : (1 - H.spectralExpansion) * Y ≤
      (1 - H.spectralExpansion) * (G.spectralExpansion ^ 2 * X) :=
    mul_le_mul_of_nonneg_left hYle (sub_nonneg.2 hH1)
  have hpos : 0 ≤ G.spectralExpansion ^ 2 * (1 - H.spectralExpansion) * X := by
    have : 0 ≤ 1 - H.spectralExpansion := sub_nonneg.2 hH1
    positivity
  refine abs_le.2 ⟨?_, ?_⟩
  · nlinarith
  · linarith

/-- Equivalent spectral-gap form of `spectralExpansion_derandomizedSquare_le`:
`(1 - λ(G)²) (1 - λ(H)) ≤ 1 - λ(G ⓢ H)`. -/
theorem one_sub_spectralExpansion_derandomizedSquare :
    (1 - G.spectralExpansion ^ 2) * (1 - H.spectralExpansion) ≤
      1 - (G.derandomizedSquare H).spectralExpansion := by
  linarith [G.spectralExpansion_derandomizedSquare_le H]

/-- **Operator-norm form of spectral gap amplification** on `orthogonalSubmodule V`:
the operator norm of `(G ⓢ H).orthogonalWalk` on functions orthogonal to the constants satisfies
`‖W_{G ⓢ H}|_{1ᗮ}‖ ≤ 1 - (1 - ‖W_G|_{1ᗮ}‖²) (1 - ‖W_H|_{1ᗮ}‖)`. -/
theorem norm_orthogonalWalk_derandomizedSquare_le :
    ‖(G.derandomizedSquare H).orthogonalWalk.toContinuousLinearMap‖ ≤
      1 - (1 - ‖G.orthogonalWalk.toContinuousLinearMap‖ ^ 2) *
        (1 - ‖H.orthogonalWalk.toContinuousLinearMap‖) := by
  simpa only [← spectralExpansion_eq_norm_orthogonalWalk] using
    G.spectralExpansion_derandomizedSquare_le H

/-- **Eigenvalue form of spectral gap amplification**: every nontrivial eigenvalue of the symmetric
walk operator of `G ⓢ H` has absolute value at most `1 - (1 - λ(G)²) (1 - λ(H))`. -/
theorem abs_orthogonalWalk_derandomizedSquare_eigenvalues_le {n : ℕ}
    (hn : Module.finrank ℝ (orthogonalSubmodule V) = n) (i : Fin n) :
    |(G.derandomizedSquare H).isSymmetric_orthogonalWalk.eigenvalues hn i| ≤
      1 - (1 - G.spectralExpansion ^ 2) * (1 - H.spectralExpansion) :=
  ((G.derandomizedSquare H).abs_orthogonalWalk_eigenvalues_le hn i).trans
    (G.spectralExpansion_derandomizedSquare_le H)

/-- The derandomized square of two graphs with spectral expansion strictly less than `1` again has
spectral expansion strictly less than `1`. -/
theorem spectralExpansion_derandomizedSquare_lt_one (hG : G.spectralExpansion < 1)
    (hH : H.spectralExpansion < 1) :
    (G.derandomizedSquare H).spectralExpansion < 1 := by
  have hG0 := G.spectralExpansion_nonneg
  have hsq : G.spectralExpansion ^ 2 < 1 := by nlinarith
  have hpos : 0 < (1 - G.spectralExpansion ^ 2) * (1 - H.spectralExpansion) :=
    mul_pos (sub_pos.2 hsq) (sub_pos.2 hH)
  linarith [G.spectralExpansion_derandomizedSquare_le H]

/-- Additive relaxation of `spectralExpansion_derandomizedSquare_le`:
`λ(G ⓢ H) ≤ λ(G)² + λ(H)`. -/
theorem spectralExpansion_derandomizedSquare_le_sq_add :
    (G.derandomizedSquare H).spectralExpansion ≤
      G.spectralExpansion ^ 2 + H.spectralExpansion := by
  have hG0 := G.spectralExpansion_nonneg
  have hH0 := H.spectralExpansion_nonneg
  have hmul : 0 ≤ G.spectralExpansion ^ 2 * H.spectralExpansion := by positivity
  linarith [G.spectralExpansion_derandomizedSquare_le H]

end SpectralGapAmplification

section ExtremalSharpness

variable {V D E : Type*} (G : RotationMap V D)

/-- Derandomized squaring with the complete graph `complete D` (with self-loops) recovers exact
graph squaring at the level of walk operators: `(G ⓢ K_D).walk = (G ^ 2).walk`. -/
theorem walk_derandomizedSquare_complete [Fintype D] :
    (G.derandomizedSquare (complete D)).walk = (G.pow 2).walk := by
  rw [walk_pow]
  refine LinearMap.ext fun f ↦ funext fun v ↦ ?_
  rw [walk_derandomizedSquare_apply, sq]
  change (𝔼 k, 𝔼 i, f (G.neighbor (G.rot (v, k)).1 ((complete D).neighbor (G.rot (v, k)).2 i))) =
    G.walk (G.walk f) v
  rw [walk_apply]
  refine expect_congr rfl fun k _ ↦ ?_
  simp only [neighbor_complete, walk_apply]
  rfl

/-- **Sharpness at `λ(H) = 0`**: derandomized squaring with `complete D` achieves equality in
`spectralExpansion_derandomizedSquare_le`, giving `λ(G ⓢ K_D) = λ(G)²`. -/
theorem spectralExpansion_derandomizedSquare_complete [Fintype V] [Fintype D] :
    (G.derandomizedSquare (complete D)).spectralExpansion = G.spectralExpansion ^ 2 := by
  rw [spectralExpansion_eq_of_walk_eq (G.walk_derandomizedSquare_complete),
    G.spectralExpansion_pow (by decide)]

/-- Derandomized squaring with pure self-loops `loops D E` makes every edge a self-loop, since
taking step `k` and immediately returning along the arrival label returns to `v`. -/
@[simp]
theorem neighbor_derandomizedSquare_loops (v : V) (p : D × E) :
    (G.derandomizedSquare (loops D E)).neighbor v p = v := by
  simp only [neighbor_derandomizedSquare, neighbor_loops]
  exact G.neighbor_neighbor_rot v p.1

/-- Derandomized squaring with `loops D E` has the identity walk operator. -/
theorem walk_derandomizedSquare_loops [Fintype D] [Fintype E] [Nonempty D] [Nonempty E] :
    (G.derandomizedSquare (loops D E)).walk = LinearMap.id :=
  LinearMap.ext fun f ↦ funext fun v ↦ by
    simp only [walk_apply, neighbor_derandomizedSquare_loops, Fintype.expect_const,
      LinearMap.id_apply]

/-- **Sharpness at `λ(H) = 1`**: on at least two vertices, derandomized squaring with `loops D E`
has spectral expansion `1`. -/
theorem spectralExpansion_derandomizedSquare_loops [Fintype V] [Fintype D] [Fintype E]
    [Nontrivial V] [Nonempty D] [Nonempty E] :
    (G.derandomizedSquare (loops D E)).spectralExpansion = 1 := by
  classical
  refine le_antisymm (G.derandomizedSquare (loops D E)).spectralExpansion_le_one ?_
  obtain ⟨u, w, huw⟩ := exists_pair_ne V
  set f : V → ℝ := fun v ↦ if v = u then 1 else if v = w then -1 else 0
  have hf_exp : 𝔼 v, f v = 0 := by
    rw [Fintype.expect_eq_sum_div_card]
    have hsum : ∑ v : V, f v = 0 := by
      have h1 : ∑ v : V, (if v = u then (1 : ℝ) else 0) = 1 := by simp
      have h2 : ∑ v : V, (if v = w then (-1 : ℝ) else 0) = -1 := by simp
      have hsplit : ∀ v : V,
          f v = (if v = u then (1 : ℝ) else 0) + (if v = w then (-1 : ℝ) else 0) := by
        intro v
        simp only [f]
        by_cases hvu : v = u
        · subst hvu
          simp [huw]
        · by_cases hvw : v = w
          · subst hvw
            simp [hvu]
          · simp [hvu, hvw]
      simp only [hsplit, sum_add_distrib, h1, h2]
      norm_num
    rw [hsum, zero_div]
  have hf_ne : f ≠ 0 := by
    intro h0
    have := congrFun h0 u
    simp [f] at this
  have hpos : 0 < 𝔼 v, f v ^ 2 := Fintype.expect_sq_pos hf_ne
  have hle := (G.derandomizedSquare (loops D E)).expect_walk_sq_le_spectralExpansion_sq_mul hf_exp
  rw [G.walk_derandomizedSquare_loops, LinearMap.id_apply] at hle
  have hsq : 1 ≤ (G.derandomizedSquare (loops D E)).spectralExpansion ^ 2 := by
    have : 1 * 𝔼 v, f v ^ 2 ≤ (G.derandomizedSquare (loops D E)).spectralExpansion ^ 2 *
        𝔼 v, f v ^ 2 := by simpa using hle
    exact le_of_mul_le_mul_right this hpos
  nlinarith [(G.derandomizedSquare (loops D E)).spectralExpansion_nonneg]

end ExtremalSharpness

section IteratedSquaring

/-- **Iterated derandomized squaring**: starting from `G₀ = G`, apply `ℓ` successive derandomized
squaring steps using auxiliary regular graphs `H k` on `IteratedProd D E k`. The vertex set `V`
stays fixed across all levels, while the degree grows multiplicatively as `|D| · |E|^ℓ`. -/
def iteratedDerandomizedSquare {V : Type*} {D E : Type u} (G : RotationMap V D)
    (H : ∀ k : ℕ, RotationMap (IteratedProd D E k) E) :
    (ℓ : ℕ) → RotationMap V (IteratedProd D E ℓ)
  | 0 => G
  | ℓ + 1 => (iteratedDerandomizedSquare G H ℓ).derandomizedSquare (H ℓ)

/-- Level `0` of iterated derandomized squaring is the original graph `G`. -/
@[simp]
theorem iteratedDerandomizedSquare_zero {V : Type*} {D E : Type u} (G : RotationMap V D)
    (H : ∀ k : ℕ, RotationMap (IteratedProd D E k) E) :
    iteratedDerandomizedSquare G H 0 = G :=
  rfl

/-- Level `ℓ + 1` of iterated derandomized squaring is the derandomized square of level `ℓ` with
`H ℓ`. -/
theorem iteratedDerandomizedSquare_succ {V : Type*} {D E : Type u} (G : RotationMap V D)
    (H : ∀ k : ℕ, RotationMap (IteratedProd D E k) E) (ℓ : ℕ) :
    iteratedDerandomizedSquare G H (ℓ + 1) =
      (iteratedDerandomizedSquare G H ℓ).derandomizedSquare (H ℓ) :=
  rfl

/-- Functoriality of iterated derandomized squaring: a homomorphism `φ : Hom G G'` induces a
homomorphism between the `ℓ`-th iterated derandomized squares with the same vertex map `φ`. -/
def Hom.iteratedDerandomizedSquare {V W : Type*} {D E : Type u}
    {G : RotationMap V D} {G' : RotationMap W D} (φ : Hom G G')
    (H : ∀ k : ℕ, RotationMap (IteratedProd D E k) E) :
    (ℓ : ℕ) → Hom (RotationMap.iteratedDerandomizedSquare G H ℓ)
      (RotationMap.iteratedDerandomizedSquare G' H ℓ)
  | 0 => φ
  | ℓ + 1 => (φ.iteratedDerandomizedSquare H ℓ).derandomizedSquare (H ℓ)

/-- The induced homomorphism of iterated derandomized squares preserves the vertex map. -/
@[simp]
theorem Hom.iteratedDerandomizedSquare_apply {V W : Type*} {D E : Type u}
    {G : RotationMap V D} {G' : RotationMap W D} (φ : Hom G G')
    (H : ∀ k : ℕ, RotationMap (IteratedProd D E k) E) (ℓ : ℕ) (v : V) :
    φ.iteratedDerandomizedSquare H ℓ v = φ v := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => exact ih

/-- Every edge of `iteratedDerandomizedSquare G H ℓ` stays within a connected component of `G`. -/
theorem reachable_neighbor_iteratedDerandomizedSquare {V : Type*} {D E : Type u}
    (G : RotationMap V D) (H : ∀ k : ℕ, RotationMap (IteratedProd D E k) E) :
    ∀ (ℓ : ℕ) (v : V) (e : IteratedProd D E ℓ),
      G.toSimpleGraph.Reachable v ((iteratedDerandomizedSquare G H ℓ).neighbor v e)
  | 0, v, e => G.reachable_neighbor v e
  | ℓ + 1, v, e =>
    let Gℓ := iteratedDerandomizedSquare G H ℓ
    (reachable_neighbor_iteratedDerandomizedSquare G H ℓ v e.1).trans
      (reachable_neighbor_iteratedDerandomizedSquare G H ℓ (Gℓ.rot (v, e.1)).1
        ((H ℓ).neighbor (Gℓ.rot (v, e.1)).2 e.2))

/-- Every walk of length `T` in `iteratedDerandomizedSquare G H ℓ` stays within a connected
component of `G`. -/
theorem reachable_neighbor_pow_iteratedDerandomizedSquare {V : Type*} {D E : Type u}
    (G : RotationMap V D) (H : ∀ k : ℕ, RotationMap (IteratedProd D E k) E) (ℓ T : ℕ)
    (v : V) (k : Fin T → IteratedProd D E ℓ) :
    G.toSimpleGraph.Reachable v (((iteratedDerandomizedSquare G H ℓ).pow T).neighbor v k) :=
  reachable_neighbor_pow_of_forall G (iteratedDerandomizedSquare G H ℓ) id
    (reachable_neighbor_iteratedDerandomizedSquare G H ℓ) T v k

/-- **One-step spectral gap growth**: if `λ(H) ≤ 1 / 4` and the spectral gap of `G` is at least
`γ ≥ 0`, then one derandomized squaring step achieves spectral gap at least
`min (5 / 4 * γ) (1 / 3)`. -/
theorem min_le_one_sub_spectralExpansion_derandomizedSquare {V D E : Type*} [Fintype V]
    [Fintype D] [Fintype E] (G : RotationMap V D) (H : RotationMap D E)
    (hH : H.spectralExpansion ≤ 1 / 4) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ : γ ≤ 1 - G.spectralExpansion) :
    min (5 / 4 * γ) (1 / 3) ≤ 1 - (G.derandomizedSquare H).spectralExpansion := by
  have hG0 := G.spectralExpansion_nonneg
  have hG1 := G.spectralExpansion_le_one
  have hgap := G.one_sub_spectralExpansion_derandomizedSquare H
  have hH' : (3 / 4 : ℝ) ≤ 1 - H.spectralExpansion := by linarith
  have hGsq : γ * (2 - γ) ≤ 1 - G.spectralExpansion ^ 2 := by
    have h1 : G.spectralExpansion ≤ 1 - γ := by linarith
    have h2 : G.spectralExpansion ^ 2 ≤ (1 - γ) ^ 2 := pow_le_pow_left₀ hG0 h1 2
    nlinarith
  have hstep : 3 / 4 * (γ * (2 - γ)) ≤ 1 - (G.derandomizedSquare H).spectralExpansion := by
    have hnn : 0 ≤ γ * (2 - γ) := mul_nonneg hγ₀ (by linarith)
    exact (mul_le_mul hGsq hH' (by norm_num) (by nlinarith)).trans'
      (by rw [mul_comm]) |>.trans hgap
  rcases le_total γ (1 / 3) with h | h
  · refine (min_le_left _ _).trans ?_
    nlinarith
  · refine (min_le_right _ _).trans ?_
    have hγ₁ : γ ≤ 1 := by linarith
    nlinarith [sq_nonneg (γ - 1)]

/-- **Iterated geometric spectral gap amplification**: if every auxiliary expander `H k` (`k < ℓ`)
has `λ(H k) ≤ 1 / 4` and `G` has spectral gap at least `γ ≥ 0`, then after `ℓ` steps of
derandomized squaring the spectral gap is at least `min ((5 / 4) ^ ℓ * γ) (1 / 3)`. -/
theorem min_pow_le_one_sub_spectralExpansion_iteratedDerandomizedSquare {V : Type*} {D E : Type u}
    [Fintype V] [Fintype D] [Fintype E] (G : RotationMap V D)
    (H : ∀ k : ℕ, RotationMap (IteratedProd D E k) E) {ℓ : ℕ}
    (hH : ∀ k < ℓ, (H k).spectralExpansion ≤ 1 / 4) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ : γ ≤ 1 - G.spectralExpansion) :
    min ((5 / 4) ^ ℓ * γ) (1 / 3) ≤ 1 - (iteratedDerandomizedSquare G H ℓ).spectralExpansion := by
  induction ℓ with
  | zero =>
    rw [pow_zero, one_mul, iteratedDerandomizedSquare_zero]
    exact (min_le_left _ _).trans hγ
  | succ ℓ ih =>
    have ih' := ih fun k hk ↦ hH k (Nat.lt_succ_of_lt hk)
    have h₀ : 0 ≤ min ((5 / 4) ^ ℓ * γ) (1 / 3) := le_min (by positivity) (by norm_num)
    refine le_trans ?_ (min_le_one_sub_spectralExpansion_derandomizedSquare
      (iteratedDerandomizedSquare G H ℓ) (H ℓ) (hH ℓ (Nat.lt_succ_self ℓ)) h₀ ih')
    refine le_min ?_ (min_le_right _ _)
    rcases le_total ((5 / 4) ^ ℓ * γ) (1 / 3) with h | h
    · rw [min_eq_left h, pow_succ]
      exact (min_le_left _ _).trans_eq (by ring)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by norm_num)

/-- **Post-threshold rapid contraction**: once `λ(G_{ℓ₁}) ≤ 2 / 3`, each subsequent derandomized
squaring step with `λ(H k) ≤ ε ≤ 1 / 9` contracts the distance above `3 ε` by a factor of `2 / 3`:
`λ(G_{ℓ₁ + m}) ≤ (2 / 3) ^ m * (2 / 3 - 3 * ε) + 3 * ε`. -/
theorem spectralExpansion_iteratedDerandomizedSquare_add_le {V : Type*} {D E : Type u}
    [Fintype V] [Fintype D] [Fintype E] (G : RotationMap V D)
    (H : ∀ k : ℕ, RotationMap (IteratedProd D E k) E) {ℓ₁ : ℕ} {ε : ℝ}
    (hε : ε ≤ 1 / 9)
    (hG : (iteratedDerandomizedSquare G H ℓ₁).spectralExpansion ≤ 2 / 3)
    (hH : ∀ k, ℓ₁ ≤ k → (H k).spectralExpansion ≤ ε) (m : ℕ) :
    (iteratedDerandomizedSquare G H (ℓ₁ + m)).spectralExpansion ≤
      (2 / 3) ^ m * (2 / 3 - 3 * ε) + 3 * ε := by
  induction m with
  | zero =>
    simpa only [Nat.add_zero, pow_zero, one_mul, sub_add_cancel] using hG
  | succ m ih =>
    have hstep :=
      (iteratedDerandomizedSquare G H (ℓ₁ + m)).spectralExpansion_derandomizedSquare_le_sq_add
        (H (ℓ₁ + m))
    have hHm : (H (ℓ₁ + m)).spectralExpansion ≤ ε := hH (ℓ₁ + m) (Nat.le_add_right ℓ₁ m)
    have hx0 : 0 ≤ (iteratedDerandomizedSquare G H (ℓ₁ + m)).spectralExpansion :=
      spectralExpansion_nonneg _
    have hpow_le : ((2 / 3 : ℝ) ^ m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hxle : (iteratedDerandomizedSquare G H (ℓ₁ + m)).spectralExpansion ≤ 2 / 3 := by
      have hcoef : 0 ≤ 2 / 3 - 3 * ε := by linarith
      have : (2 / 3 : ℝ) ^ m * (2 / 3 - 3 * ε) ≤ 1 * (2 / 3 - 3 * ε) :=
        mul_le_mul_of_nonneg_right hpow_le hcoef
      linarith
    have hsq : (iteratedDerandomizedSquare G H (ℓ₁ + m)).spectralExpansion ^ 2 ≤
        2 / 3 * (iteratedDerandomizedSquare G H (ℓ₁ + m)).spectralExpansion := by
      nlinarith
    rw [show ℓ₁ + (m + 1) = (ℓ₁ + m) + 1 from rfl, iteratedDerandomizedSquare_succ]
    calc
      (iteratedDerandomizedSquare G H (ℓ₁ + m) |>.derandomizedSquare (H (ℓ₁ + m))).spectralExpansion
          ≤ (iteratedDerandomizedSquare G H (ℓ₁ + m)).spectralExpansion ^ 2 +
              (H (ℓ₁ + m)).spectralExpansion := hstep
      _ ≤ 2 / 3 * ((2 / 3) ^ m * (2 / 3 - 3 * ε) + 3 * ε) + ε := by linarith
      _ = (2 / 3) ^ (m + 1) * (2 / 3 - 3 * ε) + 3 * ε := by
          rw [pow_succ']
          ring

end IteratedSquaring

section LogSpaceConnectivity

variable {V : Type*} {D E : Type u} [Fintype V] [DecidableEq V] [Fintype D] [Fintype E]
variable [Nonempty D] [Nonempty E]

open Classical in
omit [Nonempty E] in
/-- Under iterated derandomized squaring with auxiliary expanders satisfying `λ(H k) ≤ 1 / 4`,
once `2 |V|² |D|² 4^ℓ ≤ 3 · 5^ℓ` the transform of every connected component of a graph `G` with at
least half self-loops at each vertex has spectral expansion at most `2 / 3`. -/
private theorem spectralExpansion_iteratedDerandomizedSquare_componentGraph_le
    (G : RotationMap V D) (H : ∀ k : ℕ, RotationMap (IteratedProd D E k) E)
    (hG : ∀ v, Fintype.card D ≤ 2 * G.edgeCount v v) {ℓ : ℕ}
    (hH : ∀ k < ℓ, (H k).spectralExpansion ≤ 1 / 4)
    (hℓ : 2 * Fintype.card V ^ 2 * Fintype.card D ^ 2 * 4 ^ ℓ ≤ 3 * 5 ^ ℓ) (v₀ : V) :
    (iteratedDerandomizedSquare (G.componentGraph v₀) H ℓ).spectralExpansion ≤ 2 / 3 := by
  have : Nonempty V := ⟨v₀⟩
  set C := {v | G.toSimpleGraph.Reachable v₀ v}
  have hv₀C : v₀ ∈ C := SimpleGraph.Reachable.refl _
  have hR (v : C) : Fintype.card D ≤ 2 * (G.componentGraph v₀).edgeCount v v := by simpa using hG v
  have hCV : Fintype.card C ≤ Fintype.card V := Fintype.card_subtype_le _
  have hC : 0 < Fintype.card C := Fintype.card_pos_iff.2 ⟨⟨v₀, hv₀C⟩⟩
  have hD : 0 < Fintype.card D := Fintype.card_pos
  set γ : ℝ := 1 / (2 * Fintype.card V ^ 2 * Fintype.card D ^ 2) with hγdef
  have hγ₀ : 0 ≤ γ := by positivity
  have hγ : γ ≤ 1 - (G.componentGraph v₀).spectralExpansion := by
    refine le_trans ?_ (sub_le_sub_left
      ((G.componentGraph v₀).spectralExpansion_le_of_preconnected hR
        (G.preconnected_componentGraph v₀)) 1)
    rw [sub_sub_cancel, hγdef]
    have : (Fintype.card C : ℝ) ≤ Fintype.card V := by exact_mod_cast hCV
    gcongr
  have hgap :=
    min_pow_le_one_sub_spectralExpansion_iteratedDerandomizedSquare
      (G.componentGraph v₀) H hH hγ₀ hγ
  have hℓ' : (1 / 3 : ℝ) ≤ (5 / 4) ^ ℓ * γ := by
    have hcast : (2 * Fintype.card V ^ 2 * Fintype.card D ^ 2 * 4 ^ ℓ : ℝ) ≤ 3 * 5 ^ ℓ := by
      exact_mod_cast hℓ
    rw [hγdef, div_pow, mul_one_div, div_div, le_div_iff₀ (by positivity)]
    linarith
  rw [min_eq_right hℓ'] at hgap
  linarith

/-- **Short walks in the iterated derandomized square reach every vertex of a component**:
if `λ(H k) ≤ 1 / 4` for `k < ℓ`, at least half of the edges at each vertex of `G` are self-loops,
`2 |V|² |D|² 4^ℓ ≤ 3 · 5^ℓ`, and `|V| · 2^T ≤ 3^T`, then any two vertices `s` and `t` reachable from
each other in `G` are joined by a walk of length `T` in `iteratedDerandomizedSquare G H ℓ`. -/
theorem exists_neighbor_pow_iteratedDerandomizedSquare_eq
    (G : RotationMap V D) (H : ∀ k : ℕ, RotationMap (IteratedProd D E k) E)
    (hG : ∀ v, Fintype.card D ≤ 2 * G.edgeCount v v) {ℓ T : ℕ}
    (hH : ∀ k < ℓ, (H k).spectralExpansion ≤ 1 / 4)
    (hℓ : 2 * Fintype.card V ^ 2 * Fintype.card D ^ 2 * 4 ^ ℓ ≤ 3 * 5 ^ ℓ)
    (hT : Fintype.card V * 2 ^ T ≤ 3 ^ T)
    {s t : V} (hst : G.toSimpleGraph.Reachable s t) :
    ∃ k : Fin T → IteratedProd D E ℓ,
      ((iteratedDerandomizedSquare G H ℓ).pow T).neighbor s k = t := by
  classical
  have : Nonempty (IteratedProd D E ℓ) := ⟨IteratedProd.mk (Classical.arbitrary D)
    (Classical.arbitrary E) ℓ⟩
  set C := {v | G.toSimpleGraph.Reachable s v}
  have hsC : s ∈ C := SimpleGraph.Reachable.refl _
  have hCV : Fintype.card C ≤ Fintype.card V := Fintype.card_subtype_le _
  have hC : 0 < Fintype.card C := Fintype.card_pos_iff.2 ⟨⟨s, hsC⟩⟩
  have hlam := spectralExpansion_iteratedDerandomizedSquare_componentGraph_le G H hG hH hℓ s
  have hwalk :
      (iteratedDerandomizedSquare (G.componentGraph s) H ℓ).spectralExpansion ^ T *
        (Fintype.card C - 1) < 1 := by
    have hC1 : (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast hC
    have hCVT : (Fintype.card C : ℝ) * 2 ^ T ≤ 3 ^ T := by
      have : (Fintype.card C * 2 ^ T : ℝ) ≤ Fintype.card V * 2 ^ T := by gcongr
      exact this.trans (by exact_mod_cast hT)
    calc
      (iteratedDerandomizedSquare (G.componentGraph s) H ℓ).spectralExpansion ^ T *
          (Fintype.card C - 1)
          ≤ (2 / 3) ^ T * (Fintype.card C - 1) := by gcongr
      _ < (2 / 3) ^ T * Fintype.card C := by
            gcongr
            linarith
      _ ≤ 1 := by
            rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
            linarith
  obtain ⟨k, hk⟩ := (iteratedDerandomizedSquare (G.componentGraph s) H ℓ).exists_neighbor_pow_eq
    hwalk ⟨s, hsC⟩ ⟨t, hst⟩
  refine ⟨k, ?_⟩
  simpa only [Hom.pow_apply, Hom.iteratedDerandomizedSquare_apply, hk, componentHom_apply] using
    (((G.componentHom s).iteratedDerandomizedSquare H ℓ).pow T).neighbor_map ⟨s, hsC⟩ k

/-- **Undirected connectivity via logarithmic-length walks in the iterated derandomized square**:
on the original vertex set `V` with degree `|D| · |E|^ℓ`, `t` is reachable from `s` in `G` if and
only if some walk of length `T` in `iteratedDerandomizedSquare G H ℓ` leads from `s` to `t`. Both
`ℓ` and `T` are `O(log |V|)` for constant `|D|` and `|E|`. -/
theorem reachable_iff_exists_neighbor_pow_iteratedDerandomizedSquare
    (G : RotationMap V D) (H : ∀ k : ℕ, RotationMap (IteratedProd D E k) E)
    (hG : ∀ v, Fintype.card D ≤ 2 * G.edgeCount v v) {ℓ T : ℕ}
    (hH : ∀ k < ℓ, (H k).spectralExpansion ≤ 1 / 4)
    (hℓ : 2 * Fintype.card V ^ 2 * Fintype.card D ^ 2 * 4 ^ ℓ ≤ 3 * 5 ^ ℓ)
    (hT : Fintype.card V * 2 ^ T ≤ 3 ^ T) (s t : V) :
    G.toSimpleGraph.Reachable s t ↔
      ∃ k : Fin T → IteratedProd D E ℓ,
        ((iteratedDerandomizedSquare G H ℓ).pow T).neighbor s k = t := by
  refine ⟨exists_neighbor_pow_iteratedDerandomizedSquare_eq G H hG hH hℓ hT, ?_⟩
  rintro ⟨k, rfl⟩
  exact reachable_neighbor_pow_iteratedDerandomizedSquare G H ℓ T s k

/-- **Explicit logarithmic-depth connectivity via iterated derandomized squaring**:
choosing `ℓ = 4 * ⌈log₂ (2 |V|² |D|²)⌉` and `T = 2 * ⌈log₂ |V|⌉` discharges the numeric growth
hypotheses of `reachable_iff_exists_neighbor_pow_iteratedDerandomizedSquare` for every finite
graph `G` with at least half self-loops at each vertex. -/
theorem reachable_iff_exists_neighbor_pow_clog_iteratedDerandomizedSquare
    (G : RotationMap V D) (H : ∀ k : ℕ, RotationMap (IteratedProd D E k) E)
    (hG : ∀ v, Fintype.card D ≤ 2 * G.edgeCount v v)
    (hH : ∀ k < 4 * Nat.clog 2 (2 * Fintype.card V ^ 2 * Fintype.card D ^ 2),
      (H k).spectralExpansion ≤ 1 / 4) (s t : V) :
    G.toSimpleGraph.Reachable s t ↔
      ∃ k : Fin (2 * Nat.clog 2 (Fintype.card V)) →
          IteratedProd D E (4 * Nat.clog 2 (2 * Fintype.card V ^ 2 * Fintype.card D ^ 2)),
        ((iteratedDerandomizedSquare G H
          (4 * Nat.clog 2 (2 * Fintype.card V ^ 2 * Fintype.card D ^ 2))).pow
            (2 * Nat.clog 2 (Fintype.card V))).neighbor s k = t := by
  set m := Nat.clog 2 (2 * Fintype.card V ^ 2 * Fintype.card D ^ 2)
  set n := Nat.clog 2 (Fintype.card V)
  have hℓ : 2 * Fintype.card V ^ 2 * Fintype.card D ^ 2 * 4 ^ (4 * m) ≤ 3 * 5 ^ (4 * m) := by
    calc 2 * Fintype.card V ^ 2 * Fintype.card D ^ 2 * 4 ^ (4 * m)
        ≤ 2 ^ m * 4 ^ (4 * m) := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
      _ = (2 * 4 ^ 4) ^ m := by rw [pow_mul, ← mul_pow]
      _ ≤ (5 ^ 4) ^ m := Nat.pow_le_pow_left (by decide) m
      _ = 5 ^ (4 * m) := (pow_mul 5 4 m).symm
      _ ≤ 3 * 5 ^ (4 * m) := Nat.le_mul_of_pos_left _ (by decide)
  have hT : Fintype.card V * 2 ^ (2 * n) ≤ 3 ^ (2 * n) := by
    calc Fintype.card V * 2 ^ (2 * n)
        ≤ 2 ^ n * 2 ^ (2 * n) := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
      _ = (2 * 2 ^ 2) ^ n := by rw [pow_mul, ← mul_pow]
      _ ≤ (3 ^ 2) ^ n := Nat.pow_le_pow_left (by decide) n
      _ = 3 ^ (2 * n) := (pow_mul 3 2 n).symm
  exact reachable_iff_exists_neighbor_pow_iteratedDerandomizedSquare G H hG hH hℓ hT s t

/-- **Single-edge undirected connectivity via iterated derandomized squaring**:
when the auxiliary expanders achieve `λ(H k) ≤ ε` with `6 |V| ε ≤ 1` (and `ε ≤ 1 / 9`), after
`ℓ₁ + ℓ₂ = O(log |V|)` derandomized squaring steps every connected component collapses to diameter
one: `t` is reachable from `s` in `G` if and only if a single edge of
`iteratedDerandomizedSquare G H (ℓ₁ + ℓ₂)` joins `s` to `t`. -/
theorem reachable_iff_exists_neighbor_iteratedDerandomizedSquare
    (G : RotationMap V D) (H : ∀ k : ℕ, RotationMap (IteratedProd D E k) E)
    (hG : ∀ v, Fintype.card D ≤ 2 * G.edgeCount v v) {ℓ₁ ℓ₂ : ℕ} {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₉ : ε ≤ 1 / 9) (hεV : 6 * Fintype.card V * ε ≤ 1)
    (hH₁ : ∀ k < ℓ₁, (H k).spectralExpansion ≤ 1 / 4)
    (hH₂ : ∀ k, ℓ₁ ≤ k → (H k).spectralExpansion ≤ ε)
    (hℓ₁ : 2 * Fintype.card V ^ 2 * Fintype.card D ^ 2 * 4 ^ ℓ₁ ≤ 3 * 5 ^ ℓ₁)
    (hℓ₂ : 2 * Fintype.card V * 2 ^ ℓ₂ ≤ 3 ^ ℓ₂) (s t : V) :
    G.toSimpleGraph.Reachable s t ↔
      ∃ e : IteratedProd D E (ℓ₁ + ℓ₂),
        (iteratedDerandomizedSquare G H (ℓ₁ + ℓ₂)).neighbor s e = t := by
  classical
  refine ⟨fun hst ↦ ?_, ?_⟩
  · have : Nonempty (IteratedProd D E (ℓ₁ + ℓ₂)) :=
      ⟨IteratedProd.mk (Classical.arbitrary D) (Classical.arbitrary E) (ℓ₁ + ℓ₂)⟩
    set C := {v | G.toSimpleGraph.Reachable s v}
    have hsC : s ∈ C := SimpleGraph.Reachable.refl _
    have hCV : Fintype.card C ≤ Fintype.card V := Fintype.card_subtype_le _
    have hC : 0 < Fintype.card C := Fintype.card_pos_iff.2 ⟨⟨s, hsC⟩⟩
    have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast (hC.trans_le hCV)
    have hphase1 :=
      spectralExpansion_iteratedDerandomizedSquare_componentGraph_le G H hG hH₁ hℓ₁ s
    have hphase2 :=
      spectralExpansion_iteratedDerandomizedSquare_add_le (G.componentGraph s) H hε₉ hphase1
        hH₂ ℓ₂
    have hpow : (2 / 3 : ℝ) ^ ℓ₂ * (2 / 3 - 3 * ε) ≤ 1 / (2 * Fintype.card V) := by
      have hcast : (2 * Fintype.card V * 2 ^ ℓ₂ : ℝ) ≤ 3 ^ ℓ₂ := by exact_mod_cast hℓ₂
      have h23 : (2 / 3 : ℝ) ^ ℓ₂ ≤ 1 / (2 * Fintype.card V) := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hcoef1 : 2 / 3 - 3 * ε ≤ 1 := by linarith
      have hpow0 : 0 ≤ (2 / 3 : ℝ) ^ ℓ₂ := by positivity
      exact (mul_le_mul_of_nonneg_left hcoef1 hpow0).trans (by simpa using h23)
    have h3eps : 3 * ε ≤ 1 / (2 * Fintype.card V) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hlam :
        (iteratedDerandomizedSquare (G.componentGraph s) H (ℓ₁ + ℓ₂)).spectralExpansion ≤
          1 / Fintype.card V := by
      have hhalf : 1 / (2 * (Fintype.card V : ℝ)) + 1 / (2 * (Fintype.card V : ℝ)) =
          1 / (Fintype.card V : ℝ) := by
        field_simp
        ring
      linarith
    have hwalk :
        (iteratedDerandomizedSquare (G.componentGraph s) H (ℓ₁ + ℓ₂)).spectralExpansion ^ 1 *
          (Fintype.card C - 1) < 1 := by
      rw [pow_one]
      have hC1 : (0 : ℝ) ≤ Fintype.card C - 1 := by
        have : (1 : ℝ) ≤ Fintype.card C := by exact_mod_cast hC
        linarith
      have hlt : (Fintype.card C : ℝ) - 1 < Fintype.card V := by
        have : (Fintype.card C : ℝ) ≤ Fintype.card V := by exact_mod_cast hCV
        linarith
      calc
        (iteratedDerandomizedSquare (G.componentGraph s) H (ℓ₁ + ℓ₂)).spectralExpansion *
            (Fintype.card C - 1)
            ≤ (1 / Fintype.card V) * (Fintype.card C - 1) :=
              mul_le_mul_of_nonneg_right hlam hC1
        _ < (1 / Fintype.card V) * Fintype.card V := by gcongr
        _ = 1 := one_div_mul_cancel hV.ne'
    obtain ⟨k, hk⟩ :=
      (iteratedDerandomizedSquare (G.componentGraph s) H (ℓ₁ + ℓ₂)).exists_neighbor_pow_eq
        hwalk ⟨s, hsC⟩ ⟨t, hst⟩
    have hmap :=
      ((G.componentHom s).iteratedDerandomizedSquare H (ℓ₁ + ℓ₂)).neighbor_map ⟨s, hsC⟩ (k 0)
    have hk0 :
        (iteratedDerandomizedSquare (G.componentGraph s) H (ℓ₁ + ℓ₂)).neighbor ⟨s, hsC⟩ (k 0) =
          ⟨t, hst⟩ := by
      simpa only [neighbor_pow_succ, neighbor_pow_zero] using hk
    refine ⟨k 0, ?_⟩
    simpa only [Hom.iteratedDerandomizedSquare_apply, componentHom_apply, hk0] using hmap
  · rintro ⟨e, rfl⟩
    exact reachable_neighbor_iteratedDerandomizedSquare G H (ℓ₁ + ℓ₂) s e

end LogSpaceConnectivity

section ConcreteWitnesses

/-- Powering an expander family of spectral bound `μ` by `t` gives an expander family of
spectral bound `μ ^ t` and label type `Fin t → E`. -/
def ExpanderFamily.pow {E : Type*} [Fintype E] {μ : ℝ} (F : ExpanderFamily.{u} E μ)
    (t : ℕ) : ExpanderFamily.{u} (Fin t → E) (μ ^ t) where
  graph V _ := (F.graph V).pow t
  spectralExpansion_graph_le V _ :=
    ((F.graph V).spectralExpansion_pow_le t).trans
      (pow_le_pow_left₀ (spectralExpansion_nonneg _) (F.spectralExpansion_graph_le V) t)

/-- Elementary Bernoulli contraction bound: for `0 ≤ x ≤ 1`, `(1 - x) ^ t * (1 + t * x) ≤ 1`. -/
private theorem one_sub_pow_mul_one_add_mul_le_one {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (t : ℕ) :
    (1 - x) ^ t * (1 + (t : ℝ) * x) ≤ 1 := by
  have hbern : 1 + (t : ℝ) * x ≤ (1 + x) ^ t := one_add_mul_le_pow (by linarith) t
  have hsq : 1 - x ^ 2 ≤ 1 := by nlinarith
  have hsq0 : 0 ≤ 1 - x ^ 2 := by nlinarith
  calc (1 - x) ^ t * (1 + (t : ℝ) * x)
      ≤ (1 - x) ^ t * (1 + x) ^ t :=
        mul_le_mul_of_nonneg_left hbern (pow_nonneg (sub_nonneg.2 hx₁) t)
    _ = (1 - x ^ 2) ^ t := by rw [← mul_pow]; ring_nf
    _ ≤ 1 ^ t := pow_le_pow_left₀ hsq0 hsq t
    _ = 1 := one_pow t

/-- **Non-vacuity of arbitrary-accuracy auxiliary expander families**: for every `ε > 0`, there is
a constant-degree expander family on every finite type in `Type u` with spectral expansion at most
`ε`, obtained by taking a constant power of `expanderFamily`. -/
theorem exists_expanderFamily_le {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ℕ), Nonempty (ExpanderFamily.{u} (Fin t → Fin 120) ε) := by
  set x : ℝ := 1 / 360000
  have hx₀ : 0 ≤ x := by positivity
  have hx₁ : x ≤ 1 := by norm_num [x]
  set t : ℕ := Nat.ceil (1 / (ε * x))
  have ht : 1 / (ε * x) ≤ (t : ℝ) := Nat.le_ceil _
  have hpow : (1 - x) ^ t ≤ ε := by
    have hprod := one_sub_pow_mul_one_add_mul_le_one hx₀ hx₁ t
    have htx : 1 / ε ≤ (t : ℝ) * x := by
      have h1 : 1 ≤ (t : ℝ) * (ε * x) := (div_le_iff₀ (by positivity)).1 ht
      rw [div_le_iff₀ hε]
      linarith
    have hden : 0 < 1 + (t : ℝ) * x := by positivity
    have hbound : (1 - x) ^ t ≤ 1 / (1 + (t : ℝ) * x) := (le_div_iff₀ hden).2 hprod
    have hinv : 1 / (1 + (t : ℝ) * x) ≤ ε := by
      rw [div_le_iff₀ hden]
      have : 1 ≤ (t : ℝ) * x * ε := (div_le_iff₀ hε).1 htx
      nlinarith
    exact hbound.trans hinv
  refine ⟨t, ⟨⟨fun V _ ↦ ((expanderFamily.{u}.pow t).graph V), fun V _ ↦ ?_⟩⟩⟩
  exact ((expanderFamily.{u}.pow t).spectralExpansion_graph_le V).trans hpow

/-- A concrete constant-degree expander family of spectral expansion at most `1 / 4`, witnessing
non-vacuity of the auxiliary expander sequence in the iterated derandomized squaring theorems. -/
noncomputable def quarterExpanderFamily :
    ExpanderFamily.{u} (Fin 1080000 → Fin 120) (1 / 4) where
  graph V _ := (expanderFamily.{u}.graph V).pow 1080000
  spectralExpansion_graph_le V _ := by
    refine ((expanderFamily.{u}.graph V).spectralExpansion_pow_le 1080000).trans ?_
    refine (pow_le_pow_left₀ (spectralExpansion_nonneg _)
      (expanderFamily.{u}.spectralExpansion_graph_le V) 1080000).trans ?_
    have h := one_sub_pow_mul_one_add_mul_le_one (x := (1 / 360000 : ℝ))
      (by norm_num) (by norm_num) 1080000
    have h4 : 1 + ((1080000 : ℕ) : ℝ) * (1 / 360000) = 4 := by norm_num
    rw [h4] at h
    exact (le_div_iff₀ (show (0 : ℝ) < 4 by norm_num)).2 h

/-- **End-to-end non-vacuity of iterated derandomized squaring connectivity**:
instantiating `reachable_iff_exists_neighbor_pow_clog_iteratedDerandomizedSquare` with
`quarterExpanderFamily` decides undirected connectivity in any finite `D`-regular multigraph `G`
with at least half self-loops at each vertex using `O(log (|V| · |D|))` derandomized squaring
levels and walks of length `O(log |V|)`. -/
theorem reachable_iff_exists_neighbor_pow_quarterExpanderFamily
    {V : Type*} {D : Type} [Fintype V] [DecidableEq V] [Fintype D] [Nonempty D]
    (G : RotationMap V D) (hG : ∀ v, Fintype.card D ≤ 2 * G.edgeCount v v) (s t : V) :
    G.toSimpleGraph.Reachable s t ↔
      ∃ k : Fin (2 * Nat.clog 2 (Fintype.card V)) →
          IteratedProd D (Fin 1080000 → Fin 120)
            (4 * Nat.clog 2 (2 * Fintype.card V ^ 2 * Fintype.card D ^ 2)),
        ((iteratedDerandomizedSquare G
          (fun m ↦ quarterExpanderFamily.graph (IteratedProd D (Fin 1080000 → Fin 120) m))
          (4 * Nat.clog 2 (2 * Fintype.card V ^ 2 * Fintype.card D ^ 2))).pow
            (2 * Nat.clog 2 (Fintype.card V))).neighbor s k = t :=
  reachable_iff_exists_neighbor_pow_clog_iteratedDerandomizedSquare G
    (fun m ↦ quarterExpanderFamily.graph (IteratedProd D (Fin 1080000 → Fin 120) m)) hG
    (fun _ _ ↦ quarterExpanderFamily.spectralExpansion_graph_le _) s t

/-- A concrete `|K|²`-regular rotation map on `Bool`: edges whose first coordinate is `0` flip the
vertex, and all remaining edges are self-loops. -/
def flipOnZero (K : Type*) [DecidableEq K] [Zero K] : RotationMap Bool (K × K) where
  rot p := (if p.2.1 = 0 then !p.1 else p.1, p.2)
  rot_involutive p := by
    rcases p with ⟨b, k⟩
    dsimp only
    split_ifs <;> simp

/-- Exact spectral expansion of `flipOnZero K`: for `|K| ≥ 2`, `λ(flipOnZero K) = 1 - 2 / |K|`. -/
theorem spectralExpansion_flipOnZero (K : Type*) [Fintype K] [DecidableEq K] [Zero K]
    (hK : 2 ≤ Fintype.card K) :
    (flipOnZero K).spectralExpansion = 1 - 2 / Fintype.card K := by
  have hKpos : (0 : ℝ) < Fintype.card K := by exact_mod_cast (by omega : 0 < Fintype.card K)
  have hK2 : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast hK
  have : Nonempty K := Fintype.card_pos_iff.1 (by omega)
  have hwalk (f : Bool → ℝ) (hf : 𝔼 b, f b = 0) (b : Bool) :
      (flipOnZero K).walk f b = (1 - 2 / Fintype.card K) * f b := by
    have hneg : f (!b) = -f b := by
      rw [Fintype.expect_bool] at hf
      cases b <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
    have heq : (flipOnZero K).walk f b =
        𝔼 x : K, (f b - if x = 0 then 2 * f b else 0) := by
      rw [walk_apply, Fintype.expect_prod_type]
      refine expect_congr rfl fun x _ ↦ ?_
      change (𝔼 _ : K, f (if x = 0 then !b else b)) = f b - if x = 0 then 2 * f b else 0
      rw [Fintype.expect_const]
      split_ifs
      · rw [hneg]
        ring
      · ring
    rw [heq, expect_sub_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
      sum_ite_eq' univ (0 : K)]
    simp only [mem_univ, ite_true]
    field_simp
  have hnonneg : 0 ≤ 1 - 2 / (Fintype.card K : ℝ) := by
    rw [sub_nonneg, div_le_one hKpos]
    exact hK2
  refine le_antisymm ?_ ?_
  · refine spectralExpansion_le hnonneg fun f hf ↦ ?_
    have hsq : 𝔼 b, (flipOnZero K).walk f b ^ 2 =
        (1 - 2 / Fintype.card K) ^ 2 * 𝔼 b, f b ^ 2 := by
      rw [mul_expect]
      exact expect_congr rfl fun b _ ↦ by rw [hwalk f hf b, mul_pow]
    exact hsq.le
  · set f : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hf : 𝔼 b, f b = 0 := by rw [Fintype.expect_bool]; simp [f]
    have hf2 : 𝔼 b, f b ^ 2 = 1 := by rw [Fintype.expect_bool]; simp [f]
    have hle := (flipOnZero K).expect_walk_sq_le_spectralExpansion_sq_mul hf
    have hwf : 𝔼 b, (flipOnZero K).walk f b ^ 2 = (1 - 2 / Fintype.card K) ^ 2 := by
      rw [show (1 - 2 / (Fintype.card K : ℝ)) ^ 2 =
          (1 - 2 / (Fintype.card K : ℝ)) ^ 2 * 𝔼 b, f b ^ 2 by rw [hf2, mul_one], mul_expect]
      exact expect_congr rfl fun b _ ↦ by rw [hwalk f hf b, mul_pow]
    rw [hwf, hf2, mul_one] at hle
    exact (pow_le_pow_iff_left₀ hnonneg (spectralExpansion_nonneg _) two_ne_zero).1 hle

/-- **Concrete finite-field witness of strict spectral gap amplification**:
taking `G = flipOnZero (ZMod 17)` (`λ(G) = 15 / 17`, degree `289`) and the explicit arithmetic
expander `H = affinePlane (ZMod 17)` (`λ(H) ≤ 1 / 4`, degree `17`), the derandomized square
`G ⓢ H` has degree `17³ = 4913` (vs `17⁴ = 83521` for `G²`) and strictly smaller spectral expansion
`λ(G ⓢ H) ≤ 241 / 289 < 15 / 17 = λ(G)`. -/
theorem spectralExpansion_flipOnZero_derandomizedSquare_affinePlane_lt :
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    ((flipOnZero (ZMod 17)).derandomizedSquare (affinePlane (ZMod 17))).spectralExpansion ≤
        241 / 289 ∧
      ((flipOnZero (ZMod 17)).derandomizedSquare (affinePlane (ZMod 17))).spectralExpansion <
        (flipOnZero (ZMod 17)).spectralExpansion := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hG : (flipOnZero (ZMod 17)).spectralExpansion = 15 / 17 := by
    rw [spectralExpansion_flipOnZero (ZMod 17) (by simp)]
    norm_num
  have hH : (affinePlane (ZMod 17)).spectralExpansion ≤ 1 / 4 := by
    refine (spectralExpansion_affinePlane_le (ZMod 17)).trans ?_
    rw [ZMod.card, Real.sqrt_le_left (by norm_num)]
    norm_num
  have hamp :=
    (flipOnZero (ZMod 17)).spectralExpansion_derandomizedSquare_le (affinePlane (ZMod 17))
  rw [hG] at hamp
  have h241 :
      ((flipOnZero (ZMod 17)).derandomizedSquare (affinePlane (ZMod 17))).spectralExpansion ≤
        241 / 289 := by
    nlinarith
  refine ⟨h241, ?_⟩
  rw [hG]
  linarith

end ConcreteWitnesses

end Cslib.RotationMap
