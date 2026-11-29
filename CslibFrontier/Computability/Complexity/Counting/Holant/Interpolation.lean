/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Counting.Holant.SignatureGrid
public import CslibFrontier.Computability.Complexity.Counting.Holant.Tractable
public import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
public import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring

/-!
# Holant gadgets and polynomial-interpolation reductions

This module formalizes **Holant gadgets** (open subgrids with external dangling ports), proves
the **Gadget Replacement Theorem**, constructs **series**, **parallel**, and **binary chain**
gadgets, and proves **polynomial-interpolation reductions** for both unary weight families and
diagonalizable binary chain families over arbitrary fields.

## Main definitions

* `Cslib.Complexity.Holant.HolantGadget`: a `k`-port open Holant gadget with internal vertices,
  internal edges, and `k` external ports.
* `Cslib.Complexity.Holant.HolantGadget.realize`: the `k`-ary signature realized by summing over
  all internal edge assignments of a gadget.
* `Cslib.Complexity.Holant.SignatureGrid.replaceWithGadget`: substituting a `k`-port gadget for
  a single vertex of arity `k` inside a signature grid.
* `Cslib.Complexity.Holant.seriesGadget`, `Cslib.Complexity.Holant.parallelGadget`,
  `Cslib.Complexity.Holant.chainGadget`: series composition of 2-port gadgets, parallel
  composition of `k`-port gadgets, and `t + 1`-link binary chains.
* `Cslib.Complexity.Holant.SignatureGrid.withUnaryParam`,
  `Cslib.Complexity.Holant.SignatureGrid.unaryHolantPoly`: parameterized unary weight grids and
  their stratified polynomial representation.
* `Cslib.Complexity.Holant.SignatureGrid.withBinaryMatrix`,
  `Cslib.Complexity.Holant.SignatureGrid.binaryEigPoly`: parameterized binary-signature grids and
  their eigenvalue-basis polynomial representation.

## Main results

* `Cslib.Complexity.Holant.SignatureGrid.holant_replaceWithGadget`: exact invariance of the
  partition function under replacing a vertex carrying `G.realize` by the internal gadget `G`.
* `Cslib.Complexity.Holant.realize_seriesGadget`, `Cslib.Complexity.Holant.realize_parallelGadget`,
  `Cslib.Complexity.Holant.realize_chainGadget`: exact algebraic semantics of series, parallel,
  and chain gadgets (matrix multiplication, pointwise product, and matrix powers `M ^ (t + 1)`).
* `Cslib.Complexity.Holant.SignatureGrid.holant_withUnaryParam_eq_lagrange` and
  `Cslib.Complexity.Holant.SignatureGrid.stratifiedHolant_eq_lagrange`: Lagrange interpolation
  recovery of arbitrary unary weights and stratified pinning counts from `|S| + 1` distinct nodes.
* `Cslib.Complexity.Holant.SignatureGrid.holant_chain_interpolate`: eigenvalue-chain polynomial
  interpolation reducing any target `P * diag(1, z) * Q` on a set `S` of binary vertices to
  `|S| + 1` positive-length chain queries `M ^ (r + 1)` whenever `λ₁ / λ₀` is not a root of unity
  of order `≤ |S|`.
* `Cslib.Complexity.Holant.holant_ising_chain_interpolate_eq` and
  `Cslib.Complexity.Holant.holant_ising_chain_interpolate_diseq`: concrete non-vacuous
  applications interpolating `=_2` and `≠_2` from chains of the symmetric Ising matrix
  `!![2, 1; 1, 2]` over `ℚ`.
-/

@[expose] public section

namespace Cslib.Complexity.Holant

open Matrix Finset Polynomial

/-! ### Holant gadgets and the Gadget Replacement Theorem -/

/-- A `k`-port open Holant gadget over domain `D` and weights `K`, with internal vertices `V`,
internal edges `E`, and `k` external dangling ports (`Fin k`). -/
structure HolantGadget (D K V E : Type*) [Fintype V] [Fintype E] [DecidableEq E]
    [CommSemiring K] (k : ℕ) where
  /-- Arity of each internal vertex. -/
  arity : V → ℕ
  /-- Incidence map sending each half-edge of an internal vertex either to an internal edge
  (`Sum.inl e`) or to an external port (`Sum.inr p`). -/
  incident : (v : V) → Fin (arity v) → E ⊕ Fin k
  /-- Signature attached to each internal vertex. -/
  sig : (v : V) → Signature D K (arity v)

/-- The `k`-ary signature realized by a `k`-port gadget, obtained by summing the product of
internal vertex weights over all assignments to internal edges. -/
def HolantGadget.realize {D K V E : Type*} [Fintype D] [Fintype V] [Fintype E] [DecidableEq E]
    [CommSemiring K] {k : ℕ} (G : HolantGadget D K V E k) : Signature D K k :=
  fun x => ∑ τ : E → D, ∏ v : V, G.sig v (fun i => Sum.elim τ x (G.incident v i))

/-- Replace a single vertex `v₀` of `Ω` with a `Ω.arity v₀`-port gadget `G`, wiring each external
port `p` of `G` to the edge `Ω.incident v₀ p`. -/
def SignatureGrid.replaceWithGadget {D K V E Vg Eg : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Vg] [Fintype Eg] [DecidableEq Eg] [CommSemiring K]
    (Ω : SignatureGrid D K V E) (v₀ : V)
    (G : HolantGadget D K Vg Eg (Ω.arity v₀)) :
    SignatureGrid D K ({ v : V // v ≠ v₀ } ⊕ Vg) (E ⊕ Eg) where
  arity := Sum.elim (fun v => Ω.arity v.1) G.arity
  incident := fun u =>
    match u with
    | Sum.inl v => fun i => Sum.inl (Ω.incident v.1 i)
    | Sum.inr w => fun i =>
        match G.incident w i with
        | Sum.inl e => Sum.inr e
        | Sum.inr p => Sum.inl (Ω.incident v₀ p)
  sig := fun u =>
    match u with
    | Sum.inl v => Ω.sig v.1
    | Sum.inr w => G.sig w

/-- **Gadget Replacement Theorem**: if vertex `v₀` of `Ω` carries the signature `G.realize`
realized by a gadget `G`, then replacing `v₀` by the internal grid of `G` preserves `holant`
identically. -/
theorem SignatureGrid.holant_replaceWithGadget {D K V E Vg Eg : Type*}
    [Fintype D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype Vg] [Fintype Eg] [DecidableEq Eg] [CommSemiring K]
    (Ω : SignatureGrid D K V E) (v₀ : V)
    (G : HolantGadget D K Vg Eg (Ω.arity v₀))
    (hsig : Ω.sig v₀ = G.realize) :
    (Ω.replaceWithGadget v₀ G).holant = Ω.holant := by
  unfold SignatureGrid.holant SignatureGrid.assignmentWeight
  let eEdge : ((E → D) × (Eg → D)) ≃ (E ⊕ Eg → D) :=
    (Equiv.sumArrowEquivProdArrow E Eg D).symm
  rw [← Fintype.sum_equiv eEdge _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsplit : ∀ τ : Eg → D,
      (∏ u : { v : V // v ≠ v₀ } ⊕ Vg,
        (Ω.replaceWithGadget v₀ G).sig u
          (fun i => eEdge (σ, τ) ((Ω.replaceWithGadget v₀ G).incident u i))) =
      (∏ v ∈ Finset.univ.erase v₀, Ω.sig v (fun i => σ (Ω.incident v i))) *
      (∏ w : Vg, G.sig w (fun i =>
        Sum.elim τ (fun p => σ (Ω.incident v₀ p)) (G.incident w i))) := by
    intro τ
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_bij (fun v _ => v.1) ?_ ?_ ?_ ?_
      · intro v _; exact Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro v hv; exact ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩
      · intro v _; rfl
    · refine Finset.prod_congr rfl fun w _ => ?_
      congr 1
      funext i
      cases hinc : G.incident w i <;>
        simp [SignatureGrid.replaceWithGadget, eEdge, hinc]
  simp_rw [hsplit, ← Finset.mul_sum]
  change (∏ v ∈ Finset.univ.erase v₀, Ω.sig v (fun i => σ (Ω.incident v i))) *
      G.realize (fun p => σ (Ω.incident v₀ p)) =
    ∏ v : V, Ω.sig v (fun i => σ (Ω.incident v i))
  rw [← hsig, mul_comm]
  exact Finset.mul_prod_erase Finset.univ (fun v => Ω.sig v (fun i => σ (Ω.incident v i)))
    (Finset.mem_univ v₀)

/-! ### Series, parallel, and binary chain gadgets -/

/-- Series composition of two 2-port gadgets `G₁` and `G₂`, connecting port `1` of `G₁` to port
`0` of `G₂` via a fresh internal edge. -/
def seriesGadget {D K V₁ E₁ V₂ E₂ : Type*}
    [Fintype V₁] [Fintype E₁] [DecidableEq E₁]
    [Fintype V₂] [Fintype E₂] [DecidableEq E₂] [CommSemiring K]
    (G₁ : HolantGadget D K V₁ E₁ 2) (G₂ : HolantGadget D K V₂ E₂ 2) :
    HolantGadget D K (V₁ ⊕ V₂) ((E₁ ⊕ E₂) ⊕ Unit) 2 where
  arity := Sum.elim G₁.arity G₂.arity
  incident := fun u =>
    match u with
    | Sum.inl v₁ => fun i =>
        match G₁.incident v₁ i with
        | Sum.inl e₁ => Sum.inl (Sum.inl (Sum.inl e₁))
        | Sum.inr p => if p = 0 then Sum.inr 0 else Sum.inl (Sum.inr ())
    | Sum.inr v₂ => fun i =>
        match G₂.incident v₂ i with
        | Sum.inl e₂ => Sum.inl (Sum.inl (Sum.inr e₂))
        | Sum.inr p => if p = 0 then Sum.inl (Sum.inr ()) else Sum.inr 1
  sig := fun u =>
    match u with
    | Sum.inl v₁ => G₁.sig v₁
    | Sum.inr v₂ => G₂.sig v₂

/-- Series composition of two 2-port gadgets realizes matrix multiplication of their binary
signatures. -/
theorem realize_seriesGadget {D K V₁ E₁ V₂ E₂ : Type*}
    [Fintype D] [Fintype V₁] [Fintype E₁] [DecidableEq E₁]
    [Fintype V₂] [Fintype E₂] [DecidableEq E₂] [CommSemiring K]
    (G₁ : HolantGadget D K V₁ E₁ 2) (G₂ : HolantGadget D K V₂ E₂ 2)
    (x : Fin 2 → D) :
    (seriesGadget G₁ G₂).realize x =
      ∑ c : D, G₁.realize ![x 0, c] * G₂.realize ![c, x 1] := by
  unfold HolantGadget.realize
  let e1 : (((E₁ → D) × (E₂ → D)) × D) ≃ ((E₁ ⊕ E₂) ⊕ Unit → D) :=
    ((Equiv.sumArrowEquivProdArrow E₁ E₂ D).symm.prodCongr
      (Equiv.funUnique Unit D).symm).trans (Equiv.sumArrowEquivProdArrow (E₁ ⊕ E₂) Unit D).symm
  rw [← Fintype.sum_equiv e1 _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ₂ _ => ?_
  rw [Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun v₁ _ => ?_
    congr 1; funext i
    cases h : G₁.incident v₁ i with
    | inl e => simp [seriesGadget, e1, h]
    | inr p => fin_cases p <;> simp [seriesGadget, e1, h]
  · refine Finset.prod_congr rfl fun v₂ _ => ?_
    congr 1; funext i
    cases h : G₂.incident v₂ i with
    | inl e => simp [seriesGadget, e1, h]
    | inr p => fin_cases p <;> simp [seriesGadget, e1, h]

/-- Parallel composition of two `k`-port gadgets `G₁` and `G₂`, sharing the same `k` external
ports. -/
def parallelGadget {D K V₁ E₁ V₂ E₂ : Type*}
    [Fintype V₁] [Fintype E₁] [DecidableEq E₁]
    [Fintype V₂] [Fintype E₂] [DecidableEq E₂] [CommSemiring K] {k : ℕ}
    (G₁ : HolantGadget D K V₁ E₁ k) (G₂ : HolantGadget D K V₂ E₂ k) :
    HolantGadget D K (V₁ ⊕ V₂) (E₁ ⊕ E₂) k where
  arity := Sum.elim G₁.arity G₂.arity
  incident := fun u =>
    match u with
    | Sum.inl v₁ => fun i =>
        match G₁.incident v₁ i with
        | Sum.inl e₁ => Sum.inl (Sum.inl e₁)
        | Sum.inr p => Sum.inr p
    | Sum.inr v₂ => fun i =>
        match G₂.incident v₂ i with
        | Sum.inl e₂ => Sum.inl (Sum.inr e₂)
        | Sum.inr p => Sum.inr p
  sig := fun u =>
    match u with
    | Sum.inl v₁ => G₁.sig v₁
    | Sum.inr v₂ => G₂.sig v₂

/-- Parallel composition of two `k`-port gadgets realizes the pointwise (Hadamard) product of
their signatures. -/
theorem realize_parallelGadget {D K V₁ E₁ V₂ E₂ : Type*}
    [Fintype D] [Fintype V₁] [Fintype E₁] [DecidableEq E₁]
    [Fintype V₂] [Fintype E₂] [DecidableEq E₂] [CommSemiring K] {k : ℕ}
    (G₁ : HolantGadget D K V₁ E₁ k) (G₂ : HolantGadget D K V₂ E₂ k)
    (x : Fin k → D) :
    (parallelGadget G₁ G₂).realize x = G₁.realize x * G₂.realize x := by
  unfold HolantGadget.realize
  let e : ((E₁ → D) × (E₂ → D)) ≃ (E₁ ⊕ E₂ → D) :=
    (Equiv.sumArrowEquivProdArrow E₁ E₂ D).symm
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ₂ _ => ?_
  rw [Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun v₁ _ => ?_
    congr 1; funext i
    cases h : G₁.incident v₁ i <;> simp [parallelGadget, e, h]
  · refine Finset.prod_congr rfl fun v₂ _ => ?_
    congr 1; funext i
    cases h : G₂.incident v₂ i <;> simp [parallelGadget, e, h]

/-- A single binary-signature gadget of arity `2` carrying `matrixSig M`. -/
def singleBinaryGadget {D K : Type*} [CommSemiring K] (M : Matrix D D K) :
    HolantGadget D K Unit Empty 2 where
  arity := fun _ => 2
  incident := fun _ i => Sum.inr i
  sig := fun _ => matrixSig M

@[simp]
theorem realize_singleBinaryGadget {D K : Type*} [Fintype D] [CommSemiring K]
    (M : Matrix D D K) :
    (singleBinaryGadget M).realize = matrixSig M := by
  funext x
  unfold HolantGadget.realize singleBinaryGadget
  simp

/-- A binary chain gadget of `t + 1` copies of `matrixSig M` connected in series, with `t + 1`
internal vertices and `t` internal edges. -/
def chainGadget {D K : Type*} [CommSemiring K] (M : Matrix D D K) (t : ℕ) :
    HolantGadget D K (Fin (t + 1)) (Fin t) 2 where
  arity := fun _ => 2
  incident := fun r i =>
    if i = 0 then
      if h : r.val = 0 then Sum.inr 0 else Sum.inl ⟨r.val - 1, by omega⟩
    else
      if h : r.val < t then Sum.inl ⟨r.val, h⟩ else Sum.inr 1
  sig := fun _ => matrixSig M

/-- A `(t + 1)`-link binary chain gadget realizes the `(t + 1)`-st matrix power
`matrixSig (M ^ (t + 1))`. -/
theorem realize_chainGadget {D K : Type*} [Fintype D] [DecidableEq D] [CommSemiring K]
    (M : Matrix D D K) (t : ℕ) :
    (chainGadget M t).realize = matrixSig (M ^ (t + 1)) := by
  induction t with
  | zero =>
    funext x
    unfold HolantGadget.realize chainGadget
    rw [pow_one, Fintype.sum_unique, Fin.prod_univ_one]
    unfold matrixSig
    simp
  | succ t ih =>
    funext x
    unfold HolantGadget.realize
    let e : ((Fin t → D) × D) ≃ (Fin (t + 1) → D) :=
      { toFun := fun ⟨τ', c⟩ => Fin.snoc τ' c
        invFun := fun τ => (Fin.init τ, τ (Fin.last t))
        left_inv := fun ⟨τ', c⟩ => by
          ext i
          · simp [Fin.init, Fin.snoc]
          · simp [Fin.snoc]
        right_inv := fun τ => Fin.snoc_init_self τ }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
    have hpow : matrixSig (M ^ (t + 2)) x =
        ∑ c : D, matrixSig (M ^ (t + 1)) ![x 0, c] * M c (x 1) := by
      unfold matrixSig
      rw [pow_succ, Matrix.mul_apply]
      rfl
    rw [hpow]
    refine Finset.sum_congr rfl fun c _ => ?_
    have ihc := congrFun ih ![x 0, c]
    unfold HolantGadget.realize at ihc
    rw [← ihc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun r _ => ?_
      change M _ _ = M _ _
      congr 1
      · simp only [chainGadget, Fin.val_castSucc, ↓reduceIte]
        split_ifs with h0
        · rfl
        · simp only [Sum.elim_inl]
          have hlt : r.val - 1 < t := by omega
          have hcs : (⟨r.val - 1, by omega⟩ : Fin (t + 1)) = Fin.castSucc ⟨r.val - 1, hlt⟩ := rfl
          rw [hcs]
          simp [e, Fin.snoc, hlt]
      · simp only [chainGadget, Fin.val_castSucc, Fin.one_eq_zero_iff]
        by_cases hrt : r.val < t
        · have hrt1 : r.val < t + 1 := by omega
          simp only [hrt, hrt1, ↓reduceDIte]
          have hcs : (⟨r.val, hrt1⟩ : Fin (t + 1)) = Fin.castSucc ⟨r.val, hrt⟩ := rfl
          rw [hcs]
          simp [e, Fin.snoc, hrt]; rfl
        · have hreq : r.val = t := by omega
          have hrt1 : r.val < t + 1 := by omega
          simp only [hrt, hrt1, ↓reduceDIte]
          have hlast : (⟨r.val, hrt1⟩ : Fin (t + 1)) = Fin.last t := Fin.ext hreq
          rw [hlast]
          simp [e, Fin.snoc]
    · change M _ _ = M c (x 1)
      simp only [chainGadget, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, ↓reduceIte, lt_self_iff_false, Sum.elim_inl, Sum.elim_inr]
      congr 1
      have hlast : (⟨t + 1 - 1, by omega⟩ : Fin (t + 1)) = Fin.last t := by ext; simp
      rw [hlast]
      simp [e, Fin.snoc]

/-! ### Unary weight polynomial-interpolation reductions -/

section UnaryInterpolation

/-- Replace the signature of every vertex `v ∈ S` (where `Ω.arity v = 1`) by a unary weight
function `w : Bool → K`. -/
def SignatureGrid.withUnaryWeight {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 1)
    (w : Bool → K) : SignatureGrid Bool K V E where
  arity := Ω.arity
  incident := Ω.incident
  sig := fun v =>
    if hv : v ∈ S then
      fun x => w (x ⟨0, by rw [hS v hv]; decide⟩)
    else
      Ω.sig v

/-- Replace the signature of every vertex `v ∈ S` (of arity 1) by the parameterized unary
signature `[1, t]`. -/
def SignatureGrid.withUnaryParam {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 1)
    (t : K) : SignatureGrid Bool K V E :=
  Ω.withUnaryWeight S hS (fun b => if b then t else 1)

/-- Number of vertices `v ∈ S` whose unique incident edge is assigned `true` by `σ`. -/
def SignatureGrid.unaryTrueCount {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 1)
    (σ : E → Bool) : ℕ :=
  (S.attach.filter fun v => σ (Ω.incident v.1 ⟨0, by rw [hS v.1 v.2]; decide⟩) = true).card

theorem SignatureGrid.unaryTrueCount_le {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 1)
    (σ : E → Bool) :
    Ω.unaryTrueCount S hS σ ≤ S.card := by
  unfold unaryTrueCount
  calc (S.attach.filter _).card ≤ S.attach.card := Finset.card_filter_le _ _
    _ = S.card := Finset.card_attach

/-- The `j`-th stratified Holant sum: sum over edge assignments `σ` assigning `true` to exactly
`j` vertices of `S`, weighted by the product of all signatures outside `S`. -/
def SignatureGrid.stratifiedHolant {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 1)
    (j : ℕ) : K :=
  ∑ σ ∈ Finset.univ.filter (fun σ : E → Bool => Ω.unaryTrueCount S hS σ = j),
    ∏ v ∈ Sᶜ, Ω.sig v (fun i => σ (Ω.incident v i))

/-- The univariate polynomial `∑ j ≤ |S|, stratifiedHolant Ω S hS j * X ^ j` capturing
`(Ω.withUnaryParam S hS t).holant` as a polynomial in `t`. -/
noncomputable def SignatureGrid.unaryHolantPoly {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 1) : K[X] :=
  ∑ j ∈ Finset.range (S.card + 1), C (Ω.stratifiedHolant S hS j) * X ^ j

theorem SignatureGrid.unaryHolantPoly_coeff {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 1) (j : ℕ) :
    (Ω.unaryHolantPoly S hS).coeff j =
      if j ≤ S.card then Ω.stratifiedHolant S hS j else 0 := by
  unfold unaryHolantPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem SignatureGrid.unaryHolantPoly_natDegree_le {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 1) :
    (Ω.unaryHolantPoly S hS).natDegree ≤ S.card := by
  unfold unaryHolantPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  have hle : j ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hle

theorem SignatureGrid.unaryHolantPoly_degree_lt {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 1)
    {m : ℕ} (hm : S.card < m) :
    (Ω.unaryHolantPoly S hS).degree < m := by
  by_cases h0 : Ω.unaryHolantPoly S hS = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe m
  · rw [Polynomial.degree_eq_natDegree h0]
    exact_mod_cast lt_of_le_of_lt (Ω.unaryHolantPoly_natDegree_le S hS) hm

/-- Evaluating `unaryHolantPoly` at `t` gives the exact Holant value
`(Ω.withUnaryParam S hS t).holant`. -/
theorem SignatureGrid.holant_withUnaryParam_eq_eval {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 1) (t : K) :
    (Ω.withUnaryParam S hS t).holant = (Ω.unaryHolantPoly S hS).eval t := by
  unfold holant assignmentWeight unaryHolantPoly
  rw [Polynomial.eval_finsetSum]
  simp_rw [eval_mul, eval_C, eval_pow, eval_X]
  have hweight : ∀ σ : E → Bool,
      (∏ v : V, (Ω.withUnaryParam S hS t).sig v
        (fun i => σ ((Ω.withUnaryParam S hS t).incident v i))) =
      (∏ v ∈ Sᶜ, Ω.sig v (fun i => σ (Ω.incident v i))) * t ^ (Ω.unaryTrueCount S hS σ) := by
    intro σ
    rw [← Finset.prod_compl_mul_prod S]
    congr 1
    · refine Finset.prod_congr rfl fun v hv => ?_
      have hnot : v ∉ S := Finset.mem_compl.mp hv
      simp [withUnaryParam, withUnaryWeight, hnot]
    · rw [← Finset.prod_attach S]
      have hterm : ∀ v : { x // x ∈ S },
          (Ω.withUnaryParam S hS t).sig v.1
            (fun i => σ ((Ω.withUnaryParam S hS t).incident v.1 i)) =
          if σ (Ω.incident v.1 ⟨0, by rw [hS v.1 v.2]; decide⟩) = true then t else 1 := by
        intro v
        simp [withUnaryParam, withUnaryWeight, v.2]
      simp_rw [hterm]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rfl
  simp_rw [hweight]
  have hgroup :
      ∑ σ : E → Bool,
        (∏ v ∈ Sᶜ, Ω.sig v (fun i => σ (Ω.incident v i))) * t ^ (Ω.unaryTrueCount S hS σ) =
      ∑ j ∈ Finset.range (S.card + 1),
        ∑ σ ∈ Finset.univ.filter (fun σ : E → Bool => Ω.unaryTrueCount S hS σ = j),
          (∏ v ∈ Sᶜ, Ω.sig v (fun i => σ (Ω.incident v i))) * t ^ j := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Ω.unaryTrueCount S hS)
      (t := Finset.range (S.card + 1))
      (fun σ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Ω.unaryTrueCount_le S hS σ)))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ hσ => ?_
    rw [(Finset.mem_filter.mp hσ).2]
  rw [hgroup]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  rfl

/-- **Unary Weight Interpolation Theorem**: over any field `K`, the Holant value with unary
weight `[1, z]` on `S` is recovered as an explicit Lagrange linear combination of the Holant
values at any `m > |S|` distinct field parameters `t : Fin m → K`. -/
theorem SignatureGrid.holant_withUnaryParam_eq_lagrange {K V E : Type*} [Field K]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 1)
    {m : ℕ} (hm : S.card < m) {t : Fin m → K} (ht : Function.Injective t) (z : K) :
    (Ω.withUnaryParam S hS z).holant =
      ∑ r : Fin m,
        (Lagrange.basis Finset.univ t r).eval z * (Ω.withUnaryParam S hS (t r)).holant := by
  rw [Ω.holant_withUnaryParam_eq_eval S hS z]
  simp_rw [Ω.holant_withUnaryParam_eq_eval S hS]
  have hdeg : (Ω.unaryHolantPoly S hS).degree < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Ω.unaryHolantPoly_degree_lt S hS hm
  exact Lagrange.eval_eq_sum_eval_basis_mul_eval (ht.injOn) hdeg z

/-- **Stratified Holant Recovery**: over any field `K`, each stratified Holant sum `j ≤ |S|` is
recovered as a linear combination of the `m > |S|` parameterized Holant evaluations using the
coefficients of the Lagrange basis polynomials. -/
theorem SignatureGrid.stratifiedHolant_eq_lagrange {K V E : Type*} [Field K]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 1)
    {m : ℕ} (hm : S.card < m) {t : Fin m → K} (ht : Function.Injective t)
    {j : ℕ} (hj : j ≤ S.card) :
    Ω.stratifiedHolant S hS j =
      ∑ r : Fin m,
        (Lagrange.basis Finset.univ t r).coeff j * (Ω.withUnaryParam S hS (t r)).holant := by
  have hcoeff := Lagrange.coeff_eq_sum_coeff_basis_smul_eval (R := K) (K := K)
    (s := (Finset.univ : Finset (Fin m))) (v := t) (ht.injOn)
    (q := Ω.unaryHolantPoly S hS)
    (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt (Ω.unaryHolantPoly_natDegree_le S hS) hm) j
  rw [Ω.unaryHolantPoly_coeff S hS j, ite_eq_left_iff.mpr (fun h => (h hj).elim)] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Ω.holant_withUnaryParam_eq_eval S hS (t r)]
  simp

/-- Pinning to `false` (`[1, 0]`): the `0`-th stratified sum equals
`(Ω.withUnaryWeight S hS (fun b => if b then 0 else 1)).holant`. -/
theorem SignatureGrid.holant_pin_false_eq_stratified {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 1) :
    (Ω.withUnaryWeight S hS (fun b => if b then 0 else 1)).holant =
      Ω.stratifiedHolant S hS 0 := by
  have hparam : Ω.withUnaryWeight S hS (fun b => if b then 0 else 1) =
      Ω.withUnaryParam S hS 0 := rfl
  rw [hparam, Ω.holant_withUnaryParam_eq_eval S hS 0]
  rw [← Polynomial.coeff_zero_eq_eval_zero (Ω.unaryHolantPoly S hS),
    Ω.unaryHolantPoly_coeff S hS 0]
  simp

/-- Pinning to `true` (`[0, 1]`): the `|S|`-th stratified sum equals
`(Ω.withUnaryWeight S hS (fun b => if b then 1 else 0)).holant`. -/
theorem SignatureGrid.holant_pin_true_eq_stratified {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 1) :
    (Ω.withUnaryWeight S hS (fun b => if b then 1 else 0)).holant =
      Ω.stratifiedHolant S hS S.card := by
  unfold holant assignmentWeight stratifiedHolant
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.prod_compl_mul_prod S]
  have hcompl :
      ∏ v ∈ Sᶜ, (Ω.withUnaryWeight S hS (fun b => if b then 1 else 0)).sig v
        (fun i => σ ((Ω.withUnaryWeight S hS (fun b => if b then 1 else 0)).incident v i)) =
      ∏ v ∈ Sᶜ, Ω.sig v (fun i => σ (Ω.incident v i)) := by
    refine Finset.prod_congr rfl fun v hv => ?_
    simp [withUnaryWeight, Finset.mem_compl.mp hv]
  rw [hcompl]
  by_cases hall : Ω.unaryTrueCount S hS σ = S.card
  · simp only [hall, ↓reduceIte]
    have hones :
        ∏ v ∈ S, (Ω.withUnaryWeight S hS (fun b => if b then 1 else 0)).sig v
          (fun i => σ ((Ω.withUnaryWeight S hS
            (fun b => if b then 1 else 0)).incident v i)) = 1 := by
      rw [← Finset.prod_attach S]
      refine Finset.prod_eq_one fun v _ => ?_
      have hfilt : S.attach.filter
          (fun u => σ (Ω.incident u.1 ⟨0, by rw [hS u.1 u.2]; decide⟩) = true) = S.attach :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [Finset.card_attach]; exact le_of_eq hall.symm)
      have hv_mem : v ∈ S.attach.filter
          (fun u => σ (Ω.incident u.1 ⟨0, by rw [hS u.1 u.2]; decide⟩) = true) := by
        rw [hfilt]; exact Finset.mem_attach _ _
      have hv_true := (Finset.mem_filter.mp hv_mem).2
      simp [withUnaryWeight, v.2, hv_true]
    rw [hones, mul_one]
  · simp only [hall, ↓reduceIte]
    have hex : ∃ v ∈ S.attach,
        σ (Ω.incident v.1 ⟨0, by rw [hS v.1 v.2]; decide⟩) ≠ true := by
      by_contra hnone
      push Not at hnone
      apply hall
      unfold unaryTrueCount
      rw [Finset.filter_true_of_mem (fun v hv => hnone v hv), Finset.card_attach]
    rcases hex with ⟨v, hv, hv_false⟩
    have hzero :
        ∏ u ∈ S, (Ω.withUnaryWeight S hS (fun b => if b then 1 else 0)).sig u
          (fun i => σ ((Ω.withUnaryWeight S hS
            (fun b => if b then 1 else 0)).incident u i)) = 0 := by
      rw [← Finset.prod_attach S]
      refine Finset.prod_eq_zero hv ?_
      simp [withUnaryWeight, v.2, hv_false]
    rw [hzero, mul_zero]

end UnaryInterpolation

/-! ### Diagonalizable binary chain interpolation -/

section BinaryChainInterpolation

/-- Replace the signature of every vertex `v ∈ S` (where `Ω.arity v = 2`) by the binary signature
induced by matrix `A : Matrix Bool Bool K`. -/
def SignatureGrid.withBinaryMatrix {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 2)
    (A : Matrix Bool Bool K) : SignatureGrid Bool K V E where
  arity := Ω.arity
  incident := Ω.incident
  sig := fun v =>
    if hv : v ∈ S then
      fun x => A (x ⟨0, by rw [hS v hv]; decide⟩) (x ⟨1, by rw [hS v hv]; decide⟩)
    else
      Ω.sig v

/-- Scaling the binary matrix on `S` by `c` scales the Holant partition function by `c ^ S.card`. -/
theorem SignatureGrid.holant_withBinaryMatrix_smul {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 2)
    (c : K) (A : Matrix Bool Bool K) :
    (Ω.withBinaryMatrix S hS (c • A)).holant =
      c ^ S.card * (Ω.withBinaryMatrix S hS A).holant := by
  unfold holant assignmentWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.prod_compl_mul_prod S, ← Finset.prod_compl_mul_prod S]
  have hcompl :
      ∏ v ∈ Sᶜ, (Ω.withBinaryMatrix S hS (c • A)).sig v
          (fun i => σ ((Ω.withBinaryMatrix S hS (c • A)).incident v i)) =
      ∏ v ∈ Sᶜ, (Ω.withBinaryMatrix S hS A).sig v
          (fun i => σ ((Ω.withBinaryMatrix S hS A).incident v i)) := by
    refine Finset.prod_congr rfl fun v hv => ?_
    simp [withBinaryMatrix, Finset.mem_compl.mp hv]
  have hSprod :
      ∏ v ∈ S, (Ω.withBinaryMatrix S hS (c • A)).sig v
          (fun i => σ ((Ω.withBinaryMatrix S hS (c • A)).incident v i)) =
      c ^ S.card *
        ∏ v ∈ S, (Ω.withBinaryMatrix S hS A).sig v
          (fun i => σ ((Ω.withBinaryMatrix S hS A).incident v i)) := by
    rw [← Finset.prod_attach S, ← Finset.prod_attach S]
    have hterm : ∀ v : { x // x ∈ S },
        (Ω.withBinaryMatrix S hS (c • A)).sig v.1
          (fun i => σ ((Ω.withBinaryMatrix S hS (c • A)).incident v.1 i)) =
        c * (Ω.withBinaryMatrix S hS A).sig v.1
          (fun i => σ ((Ω.withBinaryMatrix S hS A).incident v.1 i)) := by
      intro v
      simp [withBinaryMatrix, v.2, smul_eq_mul]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_attach]
  rw [hcompl, hSprod]
  ring

/-- The coefficient of `z ^ j` in `(Ω.withBinaryMatrix S hS (P * diag(1, z) * Q)).holant`. -/
def SignatureGrid.binaryEigCoeff {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 2)
    (P Q : Matrix Bool Bool K) (j : ℕ) : K :=
  ∑ σ : E → Bool,
    (∏ v ∈ Sᶜ, Ω.sig v (fun i => σ (Ω.incident v i))) *
    ∑ τ ∈ Finset.univ.filter (fun τ : { v // v ∈ S } → Bool =>
        (Finset.univ.filter fun v => τ v = true).card = j),
      ∏ v : { v // v ∈ S },
        P (σ (Ω.incident v.1 ⟨0, by rw [hS v.1 v.2]; decide⟩)) (τ v) *
        Q (τ v) (σ (Ω.incident v.1 ⟨1, by rw [hS v.1 v.2]; decide⟩))

/-- The univariate polynomial of degree `≤ |S|` whose evaluation at `z` equals
`(Ω.withBinaryMatrix S hS (P * diag(1, z) * Q)).holant`. -/
noncomputable def SignatureGrid.binaryEigPoly {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 2)
    (P Q : Matrix Bool Bool K) : K[X] :=
  ∑ j ∈ Finset.range (S.card + 1), C (Ω.binaryEigCoeff S hS P Q j) * X ^ j

theorem SignatureGrid.binaryEigPoly_natDegree_le {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 2)
    (P Q : Matrix Bool Bool K) :
    (Ω.binaryEigPoly S hS P Q).natDegree ≤ S.card := by
  unfold binaryEigPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  have hle : j ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hle

theorem SignatureGrid.binaryEigPoly_degree_lt {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 2)
    (P Q : Matrix Bool Bool K) {m : ℕ} (hm : S.card < m) :
    (Ω.binaryEigPoly S hS P Q).degree < m := by
  by_cases h0 : Ω.binaryEigPoly S hS P Q = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe m
  · rw [Polynomial.degree_eq_natDegree h0]
    exact_mod_cast lt_of_le_of_lt (Ω.binaryEigPoly_natDegree_le S hS P Q) hm

/-- Evaluating `binaryEigPoly Ω S hS P Q` at `z` yields the exact Holant value when every vertex
`v ∈ S` carries `P * Matrix.diagonal (fun b => if b then z else 1) * Q`. -/
theorem SignatureGrid.holant_withBinaryMatrix_diag_eq_eval {K V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [CommSemiring K]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 2)
    (P Q : Matrix Bool Bool K) (z : K) :
    (Ω.withBinaryMatrix S hS (P * Matrix.diagonal (fun b => if b then z else 1) * Q)).holant =
      (Ω.binaryEigPoly S hS P Q).eval z := by
  unfold holant assignmentWeight binaryEigPoly
  rw [Polynomial.eval_finsetSum]
  simp_rw [eval_mul, eval_C, eval_pow, eval_X, binaryEigCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.prod_compl_mul_prod S]
  have hcompl :
      ∏ v ∈ Sᶜ, (Ω.withBinaryMatrix S hS
          (P * Matrix.diagonal (fun b => if b then z else 1) * Q)).sig v
          (fun i => σ ((Ω.withBinaryMatrix S hS
            (P * Matrix.diagonal (fun b => if b then z else 1) * Q)).incident v i)) =
      ∏ v ∈ Sᶜ, Ω.sig v (fun i => σ (Ω.incident v i)) := by
    refine Finset.prod_congr rfl fun v hv => ?_
    simp [withBinaryMatrix, Finset.mem_compl.mp hv]
  rw [hcompl]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  -- Expand `∏ v ∈ S, (P * diag(1, z) * Q) a_v b_v` over choices `τ : {v // v ∈ S} → Bool`.
  rw [← Finset.prod_attach S]
  have hentry : ∀ v : { x // x ∈ S },
      (Ω.withBinaryMatrix S hS
          (P * Matrix.diagonal (fun b => if b then z else 1) * Q)).sig v.1
          (fun i => σ ((Ω.withBinaryMatrix S hS
            (P * Matrix.diagonal (fun b => if b then z else 1) * Q)).incident v.1 i)) =
      ∑ b : Bool,
        (P (σ (Ω.incident v.1 ⟨0, by rw [hS v.1 v.2]; decide⟩)) b *
          Q b (σ (Ω.incident v.1 ⟨1, by rw [hS v.1 v.2]; decide⟩))) *
        (if b then z else 1) := by
    intro v
    simp only [withBinaryMatrix, v.2, ↓reduceDIte, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun b _ => ?_
    cases b
    · simp
    · simp; ring
  simp_rw [hentry]
  change (∏ v : { x // x ∈ S }, ∑ b : Bool, _) = _
  rw [Fintype.prod_sum]
  have hterm : ∀ τ : { x // x ∈ S } → Bool,
      (∏ v : { x // x ∈ S },
        (P (σ (Ω.incident v.1 ⟨0, by rw [hS v.1 v.2]; decide⟩)) (τ v) *
          Q (τ v) (σ (Ω.incident v.1 ⟨1, by rw [hS v.1 v.2]; decide⟩))) *
        (if τ v then z else 1)) =
      (∏ v : { x // x ∈ S },
        P (σ (Ω.incident v.1 ⟨0, by rw [hS v.1 v.2]; decide⟩)) (τ v) *
        Q (τ v) (σ (Ω.incident v.1 ⟨1, by rw [hS v.1 v.2]; decide⟩))) *
      z ^ (Finset.univ.filter fun v : { x // x ∈ S } => τ v = true).card := by
    intro τ
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun τ : { x // x ∈ S } → Bool => (Finset.univ.filter fun v => τ v = true).card)
    (t := Finset.range (S.card + 1))
    (fun τ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      calc (Finset.univ.filter fun v : { x // x ∈ S } => τ v = true).card
          ≤ (Finset.univ : Finset { x // x ∈ S }).card := Finset.card_filter_le _ _
        _ = S.card := by simp)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [(Finset.mem_filter.mp hτ).2]

/-- Matrix powers under similarity diagonalization: if `Q * P = 1`, then
`(P * diag(d) * Q) ^ r = P * diag(d ^ r) * Q` for every `r ≥ 1`. -/
theorem matrix_pow_succ_diag_conj {D K : Type*} [Fintype D] [DecidableEq D] [CommSemiring K]
    (P Q : Matrix D D K) (hQP : Q * P = 1) (d : D → K) (r : ℕ) :
    (P * Matrix.diagonal d * Q) ^ (r + 1) =
      P * Matrix.diagonal (fun b => d b ^ (r + 1)) * Q := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [pow_succ, ih]
    have hdiag : (fun i => d i ^ (r + 1) * d i) = fun b => d b ^ (r + 2) :=
      funext fun b => (pow_succ (d b) (r + 1)).symm
    calc (P * Matrix.diagonal (fun b => d b ^ (r + 1)) * Q) * (P * Matrix.diagonal d * Q)
        = P * Matrix.diagonal (fun b => d b ^ (r + 1)) * (Q * P) * Matrix.diagonal d * Q := by
            simp only [Matrix.mul_assoc]
      _ = P * (Matrix.diagonal (fun b => d b ^ (r + 1)) * Matrix.diagonal d) * Q := by
            rw [hQP, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal (fun b => d b ^ (r + 2)) * Q := by
            rw [Matrix.diagonal_mul_diagonal, hdiag]

/-- Sufficiency for injectivity of `r ↦ ρ ^ (r + 1)` on `Fin m`: holds whenever `ρ ≠ 0` and
`ρ ^ d ≠ 1` for all `1 ≤ d < m`. -/
theorem pow_succ_injective_of_not_root_of_unity {K : Type*} [Field K] {ρ : K}
    (hρ0 : ρ ≠ 0) {m : ℕ} (hroot : ∀ d : ℕ, 1 ≤ d → d < m → ρ ^ d ≠ 1) :
    Function.Injective (fun r : Fin m => ρ ^ (r.val + 1)) := by
  intro r₁ r₂ heq
  dsimp only at heq
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hd : r₂.val - r₁.val < m := by omega
    have hsplit : r₂.val + 1 = (r₁.val + 1) + (r₂.val - r₁.val) := by omega
    have hmul : ρ ^ (r₁.val + 1) * ρ ^ (r₂.val - r₁.val) = ρ ^ (r₁.val + 1) * 1 := by
      rw [← pow_add, ← hsplit, mul_one]; exact heq.symm
    exact hroot (r₂.val - r₁.val) (by omega) hd (mul_left_cancel₀ (pow_ne_zero _ hρ0) hmul)
  · have hd : r₁.val - r₂.val < m := by omega
    have hsplit : r₁.val + 1 = (r₂.val + 1) + (r₁.val - r₂.val) := by omega
    have hmul : ρ ^ (r₂.val + 1) * ρ ^ (r₁.val - r₂.val) = ρ ^ (r₂.val + 1) * 1 := by
      rw [← pow_add, ← hsplit, mul_one]; exact heq
    exact hroot (r₁.val - r₂.val) (by omega) hd (mul_left_cancel₀ (pow_ne_zero _ hρ0) hmul)

/-- **Binary Eigenvalue-Chain Polynomial Interpolation Theorem**:
Let `M = P * diag(l₀, l₁) * Q` with `Q * P = 1` and `l₀ ≠ 0` over a field `K`. Whenever the
eigenvalue ratio `ρ = l₁ / l₀` satisfies `r ↦ ρ ^ (r + 1)` injective on `Fin m` (`m > |S|`),
the Holant partition function assigning any target `P * diag(1, z) * Q` to every vertex in `S`
is recovered as an explicit Lagrange linear combination of the `m` positive-length chain-gadget
evaluations `(Ω.withBinaryMatrix S hS (M ^ (r + 1))).holant`. -/
theorem SignatureGrid.holant_chain_interpolate {K V E : Type*} [Field K]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (Ω : SignatureGrid Bool K V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 2)
    (P Q M : Matrix Bool Bool K) (l₀ l₁ : K)
    (hQP : Q * P = 1)
    (hM : M = P * Matrix.diagonal (fun b : Bool => if b then l₁ else l₀) * Q)
    (hl₀ : l₀ ≠ 0)
    {m : ℕ} (hm : S.card < m)
    (hinj : Function.Injective (fun r : Fin m => (l₁ / l₀) ^ (r.val + 1)))
    (z : K) :
    (Ω.withBinaryMatrix S hS
        (P * Matrix.diagonal (fun b : Bool => if b then z else 1) * Q)).holant =
      ∑ r : Fin m,
        (Lagrange.basis Finset.univ (fun r : Fin m => (l₁ / l₀) ^ (r.val + 1)) r).eval z *
          (((l₀ ^ (r.val + 1)) ^ S.card)⁻¹ *
            (Ω.withBinaryMatrix S hS (M ^ (r.val + 1))).holant) := by
  let u : Fin m → K := fun r => (l₁ / l₀) ^ (r.val + 1)
  have heval : ∀ r : Fin m,
      (Ω.binaryEigPoly S hS P Q).eval (u r) =
        ((l₀ ^ (r.val + 1)) ^ S.card)⁻¹ *
          (Ω.withBinaryMatrix S hS (M ^ (r.val + 1))).holant := by
    intro r
    have hMr :
        M ^ (r.val + 1) =
          (l₀ ^ (r.val + 1)) •
            (P * Matrix.diagonal (fun b : Bool => if b then u r else 1) * Q) := by
      rw [hM, matrix_pow_succ_diag_conj P Q hQP _ r.val]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext a b
      cases a <;> cases b <;> simp only [Matrix.smul_apply, Matrix.diagonal_apply,
        smul_eq_mul, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, mul_one,
        u, div_pow]
      field_simp [hl₀]
    rw [hMr, Ω.holant_withBinaryMatrix_smul S hS,
      Ω.holant_withBinaryMatrix_diag_eq_eval S hS P Q (u r)]
    have hne : (l₀ ^ (r.val + 1)) ^ S.card ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hl₀)
    field_simp [hne]
  rw [Ω.holant_withBinaryMatrix_diag_eq_eval S hS P Q z]
  have hdeg : (Ω.binaryEigPoly S hS P Q).degree < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Ω.binaryEigPoly_degree_lt S hS P Q hm
  rw [Lagrange.eval_eq_sum_eval_basis_mul_eval hinj.injOn hdeg z]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [heval r]

/-! ### Concrete non-vacuous interpolation instances over `ℚ` -/

/-- The ferromagnetic symmetric Ising edge matrix `!![2, 1; 1, 2]` over `ℚ`. -/
def isingEdgeMatrix : Matrix Bool Bool ℚ :=
  Matrix.of fun a b => if a = b then 2 else 1

theorem isingEdgeMatrix_diag_hadamard :
    isingEdgeMatrix =
      hadamardMatrix (K := ℚ) * Matrix.diagonal (fun b : Bool => if b then (1 : ℚ) else 3) *
        ((2 : ℚ)⁻¹ • hadamardMatrix (K := ℚ)) := by
  ext a b
  cases a <;> cases b <;>
    simp [isingEdgeMatrix, hadamardMatrix, Matrix.mul_apply] <;>
    norm_num

theorem hadamard_inv_mul_hadamard_rat :
    ((2 : ℚ)⁻¹ • hadamardMatrix (K := ℚ)) * hadamardMatrix (K := ℚ) = 1 := by
  ext a b
  cases a <;> cases b <;> norm_num [hadamardMatrix, Matrix.mul_apply]

theorem hadamard_diag_one_rat :
    hadamardMatrix (K := ℚ) * Matrix.diagonal (fun b : Bool => if b then (1 : ℚ) else 1) *
      ((2 : ℚ)⁻¹ • hadamardMatrix (K := ℚ)) = 1 := by
  ext a b
  cases a <;> cases b <;> norm_num [hadamardMatrix, Matrix.mul_apply]

theorem hadamard_diag_neg_one_rat :
    hadamardMatrix (K := ℚ) * Matrix.diagonal (fun b : Bool => if b then (-1 : ℚ) else 1) *
      ((2 : ℚ)⁻¹ • hadamardMatrix (K := ℚ)) = bitFlipMatrix (K := ℚ) := by
  ext a b
  cases a <;> cases b <;> norm_num [hadamardMatrix, bitFlipMatrix, Matrix.mul_apply]

private theorem one_third_pow_succ_inj (m : ℕ) :
    Function.Injective (fun r : Fin m => ((1 : ℚ) / 3) ^ (r.val + 1)) := by
  refine pow_succ_injective_of_not_root_of_unity (by norm_num) fun d hd _ heq => ?_
  have hlt : ((1 : ℚ) / 3) ^ d < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  exact ne_of_lt hlt heq

/-- Concrete interpolation instance: binary equality `=_2` (`matrixSig 1`) on any set `S` of
binary vertices is recovered over `ℚ` as an explicit Lagrange linear combination of `|S| + 1`
positive-length ferromagnetic Ising chains `isingEdgeMatrix ^ (r + 1)`. -/
theorem holant_ising_chain_interpolate_eq {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (Ω : SignatureGrid Bool ℚ V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 2) :
    (Ω.withBinaryMatrix S hS (1 : Matrix Bool Bool ℚ)).holant =
      ∑ r : Fin (S.card + 1),
        (Lagrange.basis Finset.univ
          (fun r : Fin (S.card + 1) => ((1 : ℚ) / 3) ^ (r.val + 1)) r).eval 1 *
          ((((3 : ℚ) ^ (r.val + 1)) ^ S.card)⁻¹ *
            (Ω.withBinaryMatrix S hS (isingEdgeMatrix ^ (r.val + 1))).holant) := by
  have h := Ω.holant_chain_interpolate S hS
    hadamardMatrix ((2 : ℚ)⁻¹ • hadamardMatrix) isingEdgeMatrix 3 1
    hadamard_inv_mul_hadamard_rat isingEdgeMatrix_diag_hadamard (by norm_num)
    (Nat.lt_succ_self S.card) (one_third_pow_succ_inj (S.card + 1)) 1
  rwa [hadamard_diag_one_rat] at h

/-- Concrete interpolation instance: binary disequality `≠_2` (`matrixSig bitFlipMatrix`) on any
set `S` of binary vertices is recovered over `ℚ` as an explicit Lagrange linear combination of
`|S| + 1` positive-length ferromagnetic Ising chains `isingEdgeMatrix ^ (r + 1)`. -/
theorem holant_ising_chain_interpolate_diseq {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (Ω : SignatureGrid Bool ℚ V E) (S : Finset V) (hS : ∀ v ∈ S, Ω.arity v = 2) :
    (Ω.withBinaryMatrix S hS (bitFlipMatrix (K := ℚ))).holant =
      ∑ r : Fin (S.card + 1),
        (Lagrange.basis Finset.univ
          (fun r : Fin (S.card + 1) => ((1 : ℚ) / 3) ^ (r.val + 1)) r).eval (-1) *
          ((((3 : ℚ) ^ (r.val + 1)) ^ S.card)⁻¹ *
            (Ω.withBinaryMatrix S hS (isingEdgeMatrix ^ (r.val + 1))).holant) := by
  have h := Ω.holant_chain_interpolate S hS
    hadamardMatrix ((2 : ℚ)⁻¹ • hadamardMatrix) isingEdgeMatrix 3 1
    hadamard_inv_mul_hadamard_rat isingEdgeMatrix_diag_hadamard (by norm_num)
    (Nat.lt_succ_self S.card) (one_third_pow_succ_inj (S.card + 1)) (-1)
  rwa [hadamard_diag_neg_one_rat] at h

end BinaryChainInterpolation

end Cslib.Complexity.Holant
