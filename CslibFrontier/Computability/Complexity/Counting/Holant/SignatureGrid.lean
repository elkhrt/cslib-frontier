/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CSP.PartitionFunction
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Holant signature grids and Valiant's Holant Theorem

A *signature* of arity `k` over a finite domain `D` and coefficient semiring `K` is a function
`Signature D K k := (Fin k → D) → K` assigning a weight in `K` to each local tuple of domain
values. A *signature grid* (`SignatureGrid D K V E`) attaches a signature `sig v` of arity
`arity v` to each vertex `v : V` and orders its incident edges via `incident v : Fin (arity v) → E`.
Its partition function (`SignatureGrid.holant`) sums the product of local signature evaluations
over all edge assignments `σ : E → D`.

This module also defines:

* `HalfEdgeGrid D K V E`: multigraph signature grids where every edge has exactly two half-edges
  (permitting parallel edges and self-loops), together with edge subdivision
  `HalfEdgeGrid.subdivide` into a bipartite grid with binary equality signatures
  (`holant_subdivide`).
* `BipartiteSignatureGrid D K U W E`: bipartite signature grids where left half-edges and right
  half-edges each biject with `E`.
* Tensor-power matrix actions `tensorAct M f` (covariant, `M^{⊗ k} f`) and `tensorActRow f N`
  (contravariant, `f N^{⊗ k} = (Nᵀ)^{⊗ k} f`), obeying the functor laws `tensorAct_one` and
  `tensorAct_mul`.
* **Valiant's Holant Theorem** (`BipartiteSignatureGrid.holant_holographicTransform`,
  `BipartiteSignatureGrid.holant_holographicTransform_inv`,
  `BipartiteSignatureGrid.holant_holographicTransform_field`): exact invariance of the bipartite
  Holant partition function under any pair of matrices `M, N` with `N * M = 1`, and under any
  invertible matrix `M` over a commutative ring or field.
* **Orthogonal Holant invariance** (`HalfEdgeGrid.holant_orthogonalTransform`): invariance of
  general non-bipartite multigraph Holant partition functions under orthogonal matrices
  (`Mᵀ * M = 1` and `M * Mᵀ = 1`).
* **Hadamard parity-equality identity** (`tensorAct_hadamard_eqSig`): `H^{⊗ k} (=_k) = 2 • EVEN_k`
  for `k ≥ 1`.
* **Weighted CSP bridge** (`SignatureGrid.ofCSP`, `SignatureGrid.holant_ofCSP`): exact agreement
  with `Cslib.Logic.PL.CSP.partitionFunction`.

## Main definitions

* `Cslib.Complexity.Holant.Signature`: `k`-ary signatures over domain `D` and weights `K`.
* `Cslib.Complexity.Holant.SignatureGrid`, `Cslib.Complexity.Holant.HalfEdgeGrid`,
  `Cslib.Complexity.Holant.BipartiteSignatureGrid`: general, multigraph, and bipartite grids.
* `Cslib.Complexity.Holant.tensorAct`, `Cslib.Complexity.Holant.tensorActRow`: tensor-power
  holographic basis actions.
* `Cslib.Complexity.Holant.eqSig`, `Cslib.Complexity.Holant.diseqSig`,
  `Cslib.Complexity.Holant.exactOneSig`, `Cslib.Complexity.Holant.evenParitySig`,
  `Cslib.Complexity.Holant.oddParitySig`, `Cslib.Complexity.Holant.hadamardMatrix`: standard
  signatures and the `2 × 2` Hadamard basis matrix.

## Main results

* `Cslib.Complexity.Holant.BipartiteSignatureGrid.holant_holographicTransform`: Valiant's Holant
  Theorem over any commutative semiring for any `M, N` with `N * M = 1`.
* `Cslib.Complexity.Holant.BipartiteSignatureGrid.holant_holographicTransform_field`: Valiant's
  Holant Theorem over any field for any nonsingular matrix `M`.
* `Cslib.Complexity.Holant.HalfEdgeGrid.holant_orthogonalTransform`: orthogonal basis invariance
  on general multigraphs.
* `Cslib.Complexity.Holant.tensorAct_hadamard_eqSig`: holographic transformation of equality to
  scaled even parity under the Hadamard basis.
* `Cslib.Complexity.Holant.SignatureGrid.holant_ofCSP`: exact equivalence with weighted CSP
  partition functions.
-/

@[expose] public section

namespace Cslib.Complexity.Holant

open Matrix Finset

/-! ### Signatures and standard Boolean/general signatures -/

/-- A signature of arity `k` over finite domain `D` with values in `K`. -/
abbrev Signature (D K : Type*) (k : ℕ) : Type _ := (Fin k → D) → K

/-- The Hamming weight of a Boolean tuple `x : Fin k → Bool`: the number of `true` entries. -/
def hammingWeight {k : ℕ} (x : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin k => x i = true).card

theorem hammingWeight_le {k : ℕ} (x : Fin k → Bool) : hammingWeight x ≤ k := by
  simpa only [hammingWeight, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (s := Finset.univ) (p := fun i : Fin k => x i = true)

/-- The `k`-ary equality signature `=_k`: evaluates to `1` when all `k` inputs are equal, and `0`
otherwise. -/
def eqSig {D K : Type*} [DecidableEq D] [Zero K] [One K] (k : ℕ) : Signature D K k :=
  fun x => if ∀ i j : Fin k, x i = x j then 1 else 0

/-- The unary Boolean signature `[a, b]` taking value `a` on `false` and `b` on `true`. -/
def unarySig {K : Type*} (a b : K) : Signature Bool K 1 :=
  fun x => if x 0 then b else a

/-- The binary Boolean signature given explicitly on `(false, false)`, `(false, true)`,
`(true, false)`, and `(true, true)`. -/
def binarySig {K : Type*} (f00 f01 f10 f11 : K) : Signature Bool K 2 :=
  fun x =>
    match x 0, x 1 with
    | false, false => f00
    | false, true => f01
    | true, false => f10
    | true, true => f11

/-- The binary signature defined by a `D × D` matrix `M`. -/
def matrixSig {D K : Type*} (M : Matrix D D K) : Signature D K 2 :=
  fun x => M (x 0) (x 1)

/-- The `D × D` matrix representation of a binary signature `f`. -/
def toMatrix {D K : Type*} (f : Signature D K 2) : Matrix D D K :=
  Matrix.of fun a b => f ![a, b]

@[simp]
theorem toMatrix_matrixSig {D K : Type*} (M : Matrix D D K) :
    toMatrix (matrixSig M) = M := by
  ext a b
  simp [toMatrix, matrixSig]

@[simp]
theorem matrixSig_toMatrix {D K : Type*} (f : Signature D K 2) :
    matrixSig (toMatrix f) = f := by
  funext x
  have hx : ![x 0, x 1] = x := by
    funext i
    fin_cases i <;> rfl
  simp [matrixSig, toMatrix, hx]

/-- The binary Boolean disequality signature `≠_2 = [0, 1, 0]`. -/
def diseqSig {K : Type*} [Zero K] [One K] : Signature Bool K 2 :=
  fun x => if x 0 ≠ x 1 then 1 else 0

/-- A symmetric Boolean signature of arity `k` specified by its table `w : Fin (k + 1) → K` indexed
by Hamming weight. -/
def symmetricSig {K : Type*} (k : ℕ) (w : Fin (k + 1) → K) : Signature Bool K k :=
  fun x => w ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩

/-- The `k`-ary Boolean exactly-one signature (perfect matching constraint). -/
def exactOneSig {K : Type*} [Zero K] [One K] (k : ℕ) : Signature Bool K k :=
  fun x => if hammingWeight x = 1 then 1 else 0

/-- The `k`-ary Boolean at-most-one signature (matching constraint). -/
def atMostOneSig {K : Type*} [Zero K] [One K] (k : ℕ) : Signature Bool K k :=
  fun x => if hammingWeight x ≤ 1 then 1 else 0

/-- The `k`-ary Boolean even-parity signature: `1` on inputs of even Hamming weight, `0`
otherwise. -/
def evenParitySig {K : Type*} [Zero K] [One K] (k : ℕ) : Signature Bool K k :=
  fun x => if Even (hammingWeight x) then 1 else 0

/-- The `k`-ary Boolean odd-parity signature: `1` on inputs of odd Hamming weight, `0`
otherwise. -/
def oddParitySig {K : Type*} [Zero K] [One K] (k : ℕ) : Signature Bool K k :=
  fun x => if Odd (hammingWeight x) then 1 else 0

/-- The tensor product `u 0 ⊗ ⋯ ⊗ u (k - 1)` of `k` unary functions `u i : D → K`. -/
def tensorProd {D K : Type*} [CommMonoid K] {k : ℕ} (u : Fin k → D → K) : Signature D K k :=
  fun x => ∏ i : Fin k, u i (x i)

/-- The `2 × 2` unnormalized Hadamard matrix `[[1, 1], [1, -1]]` indexed by `Bool`. -/
def hadamardMatrix {K : Type*} [Ring K] : Matrix Bool Bool K :=
  Matrix.of fun a b => if a && b then -1 else 1

@[simp]
theorem hadamardMatrix_transpose {K : Type*} [Ring K] :
    (hadamardMatrix (K := K))ᵀ = hadamardMatrix := by
  ext a b
  cases a <;> cases b <;> simp [hadamardMatrix]

theorem hadamardMatrix_mul_self {K : Type*} [Ring K] :
    hadamardMatrix (K := K) * hadamardMatrix = (2 : K) • (1 : Matrix Bool Bool K) := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, hadamardMatrix, one_add_one_eq_two]

theorem hadamardMatrix_det {K : Type*} [CommRing K] :
    (hadamardMatrix (K := K)).det = -2 := by
  rw [Matrix.det_apply]
  let s : Equiv.Perm Bool := Equiv.swap false true
  have huniv : (Finset.univ : Finset (Equiv.Perm Bool)) = {1, s} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : σ false = false
    · left
      ext b
      cases b
      · exact h
      · have hne : σ true ≠ σ false := σ.injective.ne (by decide)
        rw [h] at hne
        cases h' : σ true
        · exact (hne h').elim
        · rfl
    · right
      have htf : σ false = true := by
        cases h' : σ false
        · exact (h h').elim
        · rfl
      ext b
      cases b
      · simpa [s] using htf
      · have hne : σ true ≠ σ false := σ.injective.ne (by decide)
        rw [htf] at hne
        cases h' : σ true
        · simp [s]
        · exact (hne h').elim
  have hne : (1 : Equiv.Perm Bool) ≠ s := by
    intro h
    have := congrArg (fun e : Equiv.Perm Bool => e false) h
    simp [s] at this
  rw [huniv, Finset.sum_pair hne]
  have hsgn : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap (by decide)
  simp [hsgn, s, hadamardMatrix]
  ring

theorem hadamardMatrix_mul_inv_smul {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ((2⁻¹ : K) • hadamardMatrix) * hadamardMatrix = (1 : Matrix Bool Bool K) := by
  rw [Matrix.smul_mul, hadamardMatrix_mul_self, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-! ### General signature grids and partition functions -/

/-- A general Holant signature grid `(G, F)` on vertex type `V` and edge type `E`, over finite
domain `D` and weight semiring `K`. Each vertex `v` has arity `arity v`, ordered incident edges
`incident v : Fin (arity v) → E`, and signature `sig v`. -/
structure SignatureGrid (D K V E : Type*) where
  /-- The degree (arity) of each vertex. -/
  arity : V → ℕ
  /-- The ordered tuple of edges incident to each vertex. -/
  incident : (v : V) → Fin (arity v) → E
  /-- The signature assigned to each vertex. -/
  sig : (v : V) → Signature D K (arity v)

namespace SignatureGrid

variable {D K V E : Type*}

/-- The weight of an edge assignment `σ : E → D` in a signature grid `Ω`: the product of the
vertex signatures evaluated on their incident edges. -/
def assignmentWeight [CommMonoid K] [Fintype V] (Ω : SignatureGrid D K V E) (σ : E → D) : K :=
  ∏ v : V, Ω.sig v (fun i => σ (Ω.incident v i))

/-- **The Holant partition function** `Holant(Ω)`: the sum of `assignmentWeight` over all edge
assignments `σ : E → D`. -/
def holant [CommSemiring K] [Fintype V] [Fintype E] [DecidableEq E] [Fintype D]
    (Ω : SignatureGrid D K V E) : K :=
  ∑ σ : E → D, Ω.assignmentWeight σ

/-- Semiring homomorphisms commute with the Holant partition function. -/
theorem map_holant {L : Type*} [CommSemiring K] [CommSemiring L] [Fintype V] [Fintype E]
    [DecidableEq E] [Fintype D] (φ : K →+* L) (Ω : SignatureGrid D K V E) :
    φ Ω.holant =
      (⟨Ω.arity, Ω.incident, fun v x => φ (Ω.sig v x)⟩ : SignatureGrid D L V E).holant := by
  simp only [holant, assignmentWeight, map_sum, map_prod]

/-- Replace the signature at a single vertex `v₀` of `Ω` while keeping the underlying graph
fixed. -/
def replaceSig [DecidableEq V] (Ω : SignatureGrid D K V E) (v₀ : V)
    (f : Signature D K (Ω.arity v₀)) : SignatureGrid D K V E where
  arity := Ω.arity
  incident := Ω.incident
  sig v := if h : v = v₀ then h ▸ f else Ω.sig v

@[simp]
theorem replaceSig_sig_self [DecidableEq V] (Ω : SignatureGrid D K V E) (v₀ : V)
    (f : Signature D K (Ω.arity v₀)) : (Ω.replaceSig v₀ f).sig v₀ = f := by
  simp [replaceSig]

@[simp]
theorem replaceSig_sig_of_ne [DecidableEq V] (Ω : SignatureGrid D K V E) {v v₀ : V}
    (h : v ≠ v₀) (f : Signature D K (Ω.arity v₀)) : (Ω.replaceSig v₀ f).sig v = Ω.sig v := by
  simp [replaceSig, h]

/-- Scaling the signature at a single vertex scales the Holant partition function by the same
scalar. -/
theorem holant_replaceSig_smul [CommSemiring K] [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Fintype D] (Ω : SignatureGrid D K V E) (v₀ : V) (c : K)
    (f : Signature D K (Ω.arity v₀)) :
    (Ω.replaceSig v₀ (fun x => c * f x)).holant = c * (Ω.replaceSig v₀ f).holant := by
  simp only [holant, assignmentWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
  simp only [replaceSig_sig_self, mul_assoc]
  congr 1
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  have hne : v ≠ v₀ := Finset.ne_of_mem_erase hv
  simp [replaceSig, hne]

/-- The Holant partition function is additive in the signature of any single vertex. -/
theorem holant_replaceSig_add [CommSemiring K] [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Fintype D] (Ω : SignatureGrid D K V E) (v₀ : V)
    (f g : Signature D K (Ω.arity v₀)) :
    (Ω.replaceSig v₀ (fun x => f x + g x)).holant =
      (Ω.replaceSig v₀ f).holant + (Ω.replaceSig v₀ g).holant := by
  simp only [holant, assignmentWeight, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
  have hprod : ∀ h : Signature D K (Ω.arity v₀),
      ∏ v ∈ Finset.univ.erase v₀,
          (Ω.replaceSig v₀ h).sig v (fun i => σ ((Ω.replaceSig v₀ h).incident v i)) =
        ∏ v ∈ Finset.univ.erase v₀, Ω.sig v (fun i => σ (Ω.incident v i)) := fun h =>
    Finset.prod_congr rfl fun v hv => by
      simp [replaceSig, Finset.ne_of_mem_erase hv]
  rw [hprod (fun x => f x + g x), hprod f, hprod g]
  simp only [replaceSig_sig_self]
  exact add_mul _ _ _

/-- A zero signature at any vertex makes the Holant partition function vanish. -/
theorem holant_replaceSig_zero [CommSemiring K] [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Fintype D] (Ω : SignatureGrid D K V E) (v₀ : V) :
    (Ω.replaceSig v₀ (fun _ => 0)).holant = 0 := by
  have h := holant_replaceSig_smul Ω v₀ 0 (fun _ => 0)
  simpa using h

/-- Disjoint union of two signature grids on vertex type `V₁ ⊕ V₂` and edge type `E₁ ⊕ E₂`. -/
def disjointUnion {V₁ V₂ E₁ E₂ : Type*} (Ω₁ : SignatureGrid D K V₁ E₁)
    (Ω₂ : SignatureGrid D K V₂ E₂) : SignatureGrid D K (V₁ ⊕ V₂) (E₁ ⊕ E₂) where
  arity := Sum.elim Ω₁.arity Ω₂.arity
  incident
    | Sum.inl v => fun i => Sum.inl (Ω₁.incident v i)
    | Sum.inr v => fun i => Sum.inr (Ω₂.incident v i)
  sig
    | Sum.inl v => Ω₁.sig v
    | Sum.inr v => Ω₂.sig v

/-- **Multiplicativity of the Holant partition function under disjoint union.** -/
theorem holant_disjointUnion {V₁ V₂ E₁ E₂ : Type*} [CommSemiring K] [Fintype V₁] [Fintype V₂]
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂] [Fintype D]
    (Ω₁ : SignatureGrid D K V₁ E₁) (Ω₂ : SignatureGrid D K V₂ E₂) :
    (Ω₁.disjointUnion Ω₂).holant = Ω₁.holant * Ω₂.holant := by
  dsimp only [holant, assignmentWeight, disjointUnion]
  rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow E₁ E₂ D) _
    (fun p => (∏ v : V₁, Ω₁.sig v (fun i => p.1 (Ω₁.incident v i))) *
      (∏ v : V₂, Ω₂.sig v (fun i => p.2 (Ω₂.incident v i))))
    (fun σ => by
      rw [Fintype.prod_sum_type]
      rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- View a weighted CSP instance `F : Cslib.Logic.PL.CSP Rel V` with weight function `wt` as a
Holant signature grid whose vertices are the constraints `Fin F.length` and whose edges are the
occurring variables `F.vars.toFinset`. -/
def ofCSP {Rel V : Type*} [DecidableEq V] (wt : Rel → List D → K)
    (F : Cslib.Logic.PL.CSP Rel V) :
    SignatureGrid D K (Fin F.length) F.vars.toFinset where
  arity i := F[i].scope.length
  incident i j :=
    ⟨F[i].scope[j], by
      rw [List.mem_toFinset, Cslib.Logic.PL.CSP.vars, List.mem_flatMap]
      exact ⟨F[i], List.getElem_mem i.isLt, List.getElem_mem j.isLt⟩⟩
  sig i x := wt F[i].rel (List.ofFn x)

/-- **Weighted CSP partition functions are Holant partition functions**: `ofCSP wt F` has the exact
same partition function as `Cslib.Logic.PL.CSP.partitionFunction wt F`. -/
theorem holant_ofCSP {Rel V : Type*} [CommSemiring K] [DecidableEq V] [Fintype D] [Inhabited D]
    (wt : Rel → List D → K) (F : Cslib.Logic.PL.CSP Rel V) :
    (ofCSP wt F).holant = F.partitionFunction wt := by
  simp only [holant, assignmentWeight, Cslib.Logic.PL.CSP.partitionFunction,
    Cslib.Logic.PL.CSP.weight]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← List.prod_ofFn (f := fun i : Fin F.length =>
    (ofCSP wt F).sig i (fun j => σ ((ofCSP wt F).incident i j)))]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have hi : i < F.length := by simpa using hi₂
  simp only [List.getElem_ofFn, List.getElem_map, ofCSP]
  congr 1
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
  have hj : j < F[i].scope.length := by simpa using hj₂
  have hmem : F[i].scope[j] ∈ F.vars.toFinset := by
    rw [List.mem_toFinset, Cslib.Logic.PL.CSP.vars, List.mem_flatMap]
    exact ⟨F[i], List.getElem_mem hi, List.getElem_mem hj⟩
  simp only [List.getElem_ofFn, List.getElem_map, hmem, ↓reduceDIte]
  rfl

end SignatureGrid

/-! ### Multigraph (half-edge) grids and bipartite signature grids -/

/-- A multigraph Holant signature grid in which every edge `e : E` has exactly two half-edges
`(e, false)` and `(e, true)`. Parallel edges and self-loops are permitted, and each vertex orders
its incident half-edges by `Fin (arity v)`. -/
structure HalfEdgeGrid (D K V E : Type*) where
  /-- The degree (arity) of each vertex. -/
  arity : V → ℕ
  /-- The bijection pairing vertex half-edges with the two ends of each edge. -/
  halfEdge : (Σ v : V, Fin (arity v)) ≃ E × Bool
  /-- The signature assigned to each vertex. -/
  sig : (v : V) → Signature D K (arity v)

/-- A bipartite Holant signature grid `(G, F_L | F_R)` with left vertices `U`, right vertices `W`,
and edges `E`. Left half-edges `(u, i)` and right half-edges `(w, j)` each correspond bijectively
to `E`. -/
structure BipartiteSignatureGrid (D K U W E : Type*) where
  /-- The arity of each left vertex. -/
  leftArity : U → ℕ
  /-- The arity of each right vertex. -/
  rightArity : W → ℕ
  /-- The bijection matching left half-edges to edges `E`. -/
  leftHalfEdge : (Σ u : U, Fin (leftArity u)) ≃ E
  /-- The bijection matching right half-edges to edges `E`. -/
  rightHalfEdge : (Σ w : W, Fin (rightArity w)) ≃ E
  /-- The signature at each left vertex. -/
  leftSig : (u : U) → Signature D K (leftArity u)
  /-- The signature at each right vertex. -/
  rightSig : (w : W) → Signature D K (rightArity w)

namespace BipartiteSignatureGrid

variable {D K U W E : Type*}

/-- **The bipartite Holant partition function** `Holant(G; F_L | F_R)`. -/
def holant [CommSemiring K] [Fintype U] [Fintype W] [Fintype E] [DecidableEq E] [Fintype D]
    (Ω : BipartiteSignatureGrid D K U W E) : K :=
  ∑ σ : E → D,
    (∏ u : U, Ω.leftSig u (fun i => σ (Ω.leftHalfEdge ⟨u, i⟩))) *
      (∏ w : W, Ω.rightSig w (fun j => σ (Ω.rightHalfEdge ⟨w, j⟩)))

/-- View a bipartite signature grid as a general `SignatureGrid` on vertex set `U ⊕ W`. -/
def toSignatureGrid (Ω : BipartiteSignatureGrid D K U W E) :
    SignatureGrid D K (U ⊕ W) E where
  arity := Sum.elim Ω.leftArity Ω.rightArity
  incident
    | Sum.inl u => fun i => Ω.leftHalfEdge ⟨u, i⟩
    | Sum.inr w => fun j => Ω.rightHalfEdge ⟨w, j⟩
  sig
    | Sum.inl u => Ω.leftSig u
    | Sum.inr w => Ω.rightSig w

/-- Viewing a bipartite grid as a general `SignatureGrid` preserves its partition function. -/
theorem holant_toSignatureGrid [CommSemiring K] [Fintype U] [Fintype W] [Fintype E]
    [DecidableEq E] [Fintype D] (Ω : BipartiteSignatureGrid D K U W E) :
    Ω.toSignatureGrid.holant = Ω.holant := by
  simp only [SignatureGrid.holant, SignatureGrid.assignmentWeight, holant, toSignatureGrid]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sum_type]
  rfl

end BipartiteSignatureGrid

namespace HalfEdgeGrid

variable {D K V E : Type*}

/-- View a multigraph `HalfEdgeGrid` as a general `SignatureGrid`. -/
def toSignatureGrid (G : HalfEdgeGrid D K V E) : SignatureGrid D K V E where
  arity := G.arity
  incident v i := (G.halfEdge ⟨v, i⟩).1
  sig := G.sig

/-- The Holant partition function of a multigraph signature grid. -/
def holant [CommSemiring K] [Fintype V] [Fintype E] [DecidableEq E] [Fintype D]
    (G : HalfEdgeGrid D K V E) : K :=
  G.toSignatureGrid.holant

/-- Edge subdivision of a multigraph grid `G`: insert a binary equality vertex `=_2` on every
edge `e : E`, yielding a bipartite signature grid with edges `E × Bool`. -/
def subdivide [DecidableEq D] [Zero K] [One K] (G : HalfEdgeGrid D K V E) :
    BipartiteSignatureGrid D K V E (E × Bool) where
  leftArity := G.arity
  rightArity _ := 2
  leftHalfEdge := G.halfEdge
  rightHalfEdge :=
    { toFun p := (p.1, p.2 = 1)
      invFun eb := ⟨eb.1, if eb.2 then 1 else 0⟩
      left_inv := fun ⟨e, j⟩ => by
        fin_cases j <;> simp
      right_inv := fun ⟨e, b⟩ => by
        cases b <;> simp }
  leftSig := G.sig
  rightSig _ := eqSig 2

/-- **Edge subdivision preserves the Holant partition function**: inserting `=_2` on every edge
yields a bipartite grid with the exact same Holant value. -/
theorem holant_subdivide [CommSemiring K] [DecidableEq D] [Fintype V] [Fintype E] [DecidableEq E]
    [Fintype D] (G : HalfEdgeGrid D K V E) :
    G.subdivide.holant = G.holant := by
  classical
  dsimp only [BipartiteSignatureGrid.holant, subdivide, holant, SignatureGrid.holant,
    SignatureGrid.assignmentWeight, toSignatureGrid]
  have hterm : ∀ σ : E × Bool → D,
      (∏ e : E, eqSig (K := K) 2 (fun j : Fin 2 => σ (e, decide (j = 1)))) =
        if ∀ e : E, σ (e, false) = σ (e, true) then 1 else 0 := by
    intro σ
    simp only [eqSig]
    rw [Finset.prod_boole]
    convert if_congr
      (⟨fun h e => by simpa using h e (Finset.mem_univ e) 0 1,
        fun h e _ i j => by fin_cases i <;> fin_cases j <;> simp [h e]⟩ :
        (∀ e ∈ (Finset.univ : Finset E),
          ∀ i j : Fin 2, σ (e, decide (i = 1)) = σ (e, decide (j = 1))) ↔
        ∀ e : E, σ (e, false) = σ (e, true)) rfl rfl
  trans ∑ σ : E × Bool → D,
      if ∀ e : E, σ (e, false) = σ (e, true) then
        ∏ u : V, G.sig u (fun i => σ (G.halfEdge ⟨u, i⟩))
      else 0
  · refine Finset.sum_congr rfl fun σ _ => ?_
    change (∏ u : V, G.sig u (fun i => σ (G.halfEdge ⟨u, i⟩))) *
        (∏ e : E, eqSig (K := K) 2 (fun j : Fin 2 => σ (e, decide (j = 1)))) = _
    rw [hterm σ, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun σ e => σ (e, false))
    (fun τ eb => τ eb.1)
    (fun _ _ => Finset.mem_univ _)
    (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩)
    (fun σ hσ => ?_)
    (fun _ _ => rfl)
    (fun σ hσ => ?_)
  · have heq := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2
    funext ⟨e, b⟩
    cases b
    · rfl
    · exact heq e
  · have heq := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2
    refine Finset.prod_congr rfl fun v _ => ?_
    congr 1
    funext i
    cases hb : (G.halfEdge ⟨v, i⟩).2
    · have hpair : G.halfEdge ⟨v, i⟩ = ((G.halfEdge ⟨v, i⟩).1, false) :=
        Prod.ext rfl hb
      rw [hpair]
    · have hpair : G.halfEdge ⟨v, i⟩ = ((G.halfEdge ⟨v, i⟩).1, true) :=
        Prod.ext rfl hb
      rw [hpair, ← heq (G.halfEdge ⟨v, i⟩).1]

end HalfEdgeGrid

/-! ### Tensor-power holographic basis actions -/

section TensorAction

variable {D K : Type*} [CommSemiring K] [Fintype D]

/-- The covariant tensor-power action `M^{⊗ k} · f` of a matrix `M : Matrix D D K` on a `k`-ary
signature `f`. -/
def tensorAct {k : ℕ} (M : Matrix D D K) (f : Signature D K k) : Signature D K k :=
  fun x => ∑ y : Fin k → D, (∏ i : Fin k, M (x i) (y i)) * f y

/-- The contravariant (row) tensor-power action `f · N^{⊗ k}` of a matrix `N : Matrix D D K` on a
`k`-ary signature `f`. -/
def tensorActRow {k : ℕ} (f : Signature D K k) (N : Matrix D D K) : Signature D K k :=
  fun x => ∑ y : Fin k → D, f y * (∏ i : Fin k, N (y i) (x i))

/-- Contravariant action by `N` coincides with covariant action by `Nᵀ`. -/
theorem tensorActRow_eq_tensorAct_transpose {k : ℕ} (f : Signature D K k) (N : Matrix D D K) :
    tensorActRow f N = tensorAct Nᵀ f := by
  funext x
  simp only [tensorActRow, tensorAct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun y _ => mul_comm _ _

/-- The identity matrix acts trivially under `tensorAct`. -/
@[simp]
theorem tensorAct_one [DecidableEq D] {k : ℕ} (f : Signature D K k) :
    tensorAct (1 : Matrix D D K) f = f := by
  funext x
  simp only [tensorAct, Matrix.one_apply]
  have hprod : ∀ y : Fin k → D,
      (∏ i : Fin k, if x i = y i then (1 : K) else 0) = if y = x then 1 else 0 := by
    intro y
    rw [Finset.prod_boole]
    by_cases hy : y = x
    · subst hy
      simp
    · have hne : ¬ ∀ i ∈ (Finset.univ : Finset (Fin k)), x i = y i := by
        intro h
        exact hy (funext fun i => (h i (Finset.mem_univ i)).symm)
      simp only [hy, hne, ↓reduceIte]
  simp [hprod]

/-- **Functoriality of tensor-power action**: `(A * B)^{⊗ k} f = A^{⊗ k} (B^{⊗ k} f)`. -/
theorem tensorAct_mul {k : ℕ} (A B : Matrix D D K) (f : Signature D K k) :
    tensorAct (A * B) f = tensorAct A (tensorAct B f) := by
  funext x
  simp only [tensorAct, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hdist :
      (∏ i : Fin k, ∑ d : D, A (x i) d * B d (z i)) =
        ∑ y : Fin k → D, ∏ i : Fin k, A (x i) (y i) * B (y i) (z i) :=
    Fintype.prod_sum (fun i d => A (x i) d * B d (z i))
  rw [hdist, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

/-- The identity matrix acts trivially under `tensorActRow`. -/
@[simp]
theorem tensorActRow_one [DecidableEq D] {k : ℕ} (f : Signature D K k) :
    tensorActRow f (1 : Matrix D D K) = f := by
  rw [tensorActRow_eq_tensorAct_transpose, Matrix.transpose_one, tensorAct_one]

/-- Functoriality of contravariant tensor-power action: `(f A^{⊗ k}) B^{⊗ k} = f (A * B)^{⊗ k}`. -/
theorem tensorActRow_mul {k : ℕ} (f : Signature D K k) (A B : Matrix D D K) :
    tensorActRow (tensorActRow f A) B = tensorActRow f (A * B) := by
  rw [tensorActRow_eq_tensorAct_transpose, tensorActRow_eq_tensorAct_transpose,
    tensorActRow_eq_tensorAct_transpose, ← tensorAct_mul, Matrix.transpose_mul]

/-- `tensorAct` is additive in the signature. -/
theorem tensorAct_add {k : ℕ} (M : Matrix D D K) (f g : Signature D K k) :
    tensorAct M (fun x => f x + g x) = fun x => tensorAct M f x + tensorAct M g x := by
  funext x
  simp only [tensorAct, mul_add, Finset.sum_add_distrib]

/-- `tensorAct` commutes with scalar multiplication. -/
theorem tensorAct_smul {k : ℕ} (M : Matrix D D K) (c : K) (f : Signature D K k) :
    tensorAct M (fun x => c * f x) = fun x => c * tensorAct M f x := by
  funext x
  simp only [tensorAct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

/-- `tensorAct` preserves the zero signature. -/
@[simp]
theorem tensorAct_zero {k : ℕ} (M : Matrix D D K) :
    tensorAct M (fun _ : Fin k → D => (0 : K)) = fun _ => 0 := by
  funext x
  simp [tensorAct]

/-- Contravariant action of `N` on binary equality `=_2` produces `Nᵀ * N`. -/
theorem tensorActRow_eqSig_two [DecidableEq D] (N : Matrix D D K) :
    tensorActRow (eqSig (D := D) (K := K) 2) N = matrixSig (Nᵀ * N) := by
  funext x
  simp only [tensorActRow, matrixSig, Matrix.mul_apply, Matrix.transpose_apply, eqSig]
  have hsupp : ∀ y : Fin 2 → D,
      (if ∀ i j : Fin 2, y i = y j then (1 : K) else 0) * (∏ i : Fin 2, N (y i) (x i)) =
        if y 0 = y 1 then N (y 0) (x 0) * N (y 0) (x 1) else 0 := by
    intro y
    split_ifs with h₁ h₂ h₂
    · rw [one_mul, Fin.prod_univ_two, h₂]
    · exact (h₂ (h₁ 0 1)).elim
    · exfalso
      apply h₁
      intro i j
      fin_cases i <;> fin_cases j <;> simp [h₂]
    · rw [zero_mul]
  simp only [hsupp]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun y => y 0)
    (fun d _ => d)
    (fun _ _ => Finset.mem_univ _)
    (fun d _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun y hy => ?_)
    (fun _ _ => rfl)
    (fun _ _ => rfl)
  have h01 : y 0 = y 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
  funext i
  fin_cases i
  · rfl
  · exact h01

/-- Covariant action of `M` on binary equality `=_2` produces `M * Mᵀ`. -/
theorem tensorAct_eqSig_two [DecidableEq D] (M : Matrix D D K) :
    tensorAct M (eqSig (D := D) (K := K) 2) = matrixSig (M * Mᵀ) := by
  have h := tensorActRow_eqSig_two (D := D) (K := K) Mᵀ
  rw [tensorActRow_eq_tensorAct_transpose, Matrix.transpose_transpose] at h
  exact h

/-- Action of a matrix on a binary signature `matrixSig A` is `M * A * Mᵀ`. -/
theorem tensorAct_matrixSig (M A : Matrix D D K) :
    tensorAct M (matrixSig A) = matrixSig (M * A * Mᵀ) := by
  funext x
  simp only [tensorAct, matrixSig, Matrix.mul_apply, Matrix.transpose_apply]
  let e : (Fin 2 → D) ≃ D × D :=
    { toFun y := (y 0, y 1)
      invFun p := ![p.1, p.2]
      left_inv y := by funext i; fin_cases i <;> rfl
      right_inv _ := rfl }
  rw [Fintype.sum_equiv e _ (fun p => M (x 0) p.1 * M (x 1) p.2 * A p.1 p.2) (fun y => by
    rw [Fin.prod_univ_two]
    rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

end TensorAction

/-! ### Valiant's Holant Theorem and Orthogonal Invariance -/

namespace BipartiteSignatureGrid

variable {D K U W E : Type*}

/-- Apply a holographic basis transformation `(M, N)` to a bipartite signature grid: left
signatures are transformed covariantly by `M^{⊗ k}` and right signatures contravariantly by
`N^{⊗ d}`. -/
def holographicTransform [CommSemiring K] [Fintype D]
    (Ω : BipartiteSignatureGrid D K U W E) (M N : Matrix D D K) :
    BipartiteSignatureGrid D K U W E where
  leftArity := Ω.leftArity
  rightArity := Ω.rightArity
  leftHalfEdge := Ω.leftHalfEdge
  rightHalfEdge := Ω.rightHalfEdge
  leftSig u := tensorAct M (Ω.leftSig u)
  rightSig w := tensorActRow (Ω.rightSig w) N

/-- **Valiant's Holant Theorem** (general commutative semiring form): for any bipartite signature
grid `Ω` and matrices `M, N : Matrix D D K` satisfying `N * M = 1`, the holographic transformation
`(F_L ↦ M^{⊗ k} F_L, F_R ↦ F_R N^{⊗ d})` leaves `Holant(Ω)` identically invariant. -/
theorem holant_holographicTransform [CommSemiring K] [DecidableEq D] [Fintype U] [Fintype W]
    [Fintype E] [DecidableEq E] [Fintype D] (Ω : BipartiteSignatureGrid D K U W E)
    {M N : Matrix D D K} (hNM : N * M = 1) :
    (Ω.holographicTransform M N).holant = Ω.holant := by
  classical
  -- Bijections identifying tuples of local left/right assignments with edge assignments `E → D`.
  let eL : ((u : U) → Fin (Ω.leftArity u) → D) ≃ (E → D) :=
    { toFun y e := Sigma.uncurry y (Ω.leftHalfEdge.symm e)
      invFun τ u i := τ (Ω.leftHalfEdge ⟨u, i⟩)
      left_inv y := by
        funext u i
        change Sigma.uncurry y (Ω.leftHalfEdge.symm (Ω.leftHalfEdge ⟨u, i⟩)) = y u i
        rw [Ω.leftHalfEdge.symm_apply_apply]
        rfl
      right_inv τ := by
        funext e
        change τ (Ω.leftHalfEdge (Ω.leftHalfEdge.symm e)) = τ e
        rw [Ω.leftHalfEdge.apply_symm_apply] }
  let eR : ((w : W) → Fin (Ω.rightArity w) → D) ≃ (E → D) :=
    { toFun z e := Sigma.uncurry z (Ω.rightHalfEdge.symm e)
      invFun τ w j := τ (Ω.rightHalfEdge ⟨w, j⟩)
      left_inv z := by
        funext w j
        change Sigma.uncurry z (Ω.rightHalfEdge.symm (Ω.rightHalfEdge ⟨w, j⟩)) = z w j
        rw [Ω.rightHalfEdge.symm_apply_apply]
        rfl
      right_inv τ := by
        funext e
        change τ (Ω.rightHalfEdge (Ω.rightHalfEdge.symm e)) = τ e
        rw [Ω.rightHalfEdge.apply_symm_apply] }
  have heL_apply : ∀ y u i, eL y (Ω.leftHalfEdge ⟨u, i⟩) = y u i := fun y u i => by
    change Sigma.uncurry y (Ω.leftHalfEdge.symm (Ω.leftHalfEdge ⟨u, i⟩)) = y u i
    rw [Ω.leftHalfEdge.symm_apply_apply]
    rfl
  have heR_apply : ∀ z w j, eR z (Ω.rightHalfEdge ⟨w, j⟩) = z w j := fun z w j => by
    change Sigma.uncurry z (Ω.rightHalfEdge.symm (Ω.rightHalfEdge ⟨w, j⟩)) = z w j
    rw [Ω.rightHalfEdge.symm_apply_apply]
    rfl
  -- Expand left and right products via distributivity (`Fintype.prod_sum`) and reindex by `E → D`.
  have hL : ∀ σ : E → D,
      (∏ u : U, tensorAct M (Ω.leftSig u) (fun i => σ (Ω.leftHalfEdge ⟨u, i⟩))) =
        ∑ τL : E → D,
          (∏ e : E, M (σ e) (τL e)) *
            (∏ u : U, Ω.leftSig u (fun i => τL (Ω.leftHalfEdge ⟨u, i⟩))) := by
    intro σ
    simp only [tensorAct]
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv eL _ _ fun y => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [← Fintype.prod_sigma']
      refine Fintype.prod_equiv Ω.leftHalfEdge _ _ fun ⟨u, i⟩ => ?_
      rw [heL_apply]
    · refine Finset.prod_congr rfl fun u _ => ?_
      congr 1
      funext i
      rw [heL_apply]
  have hR : ∀ σ : E → D,
      (∏ w : W, tensorActRow (Ω.rightSig w) N (fun j => σ (Ω.rightHalfEdge ⟨w, j⟩))) =
        ∑ τR : E → D,
          (∏ w : W, Ω.rightSig w (fun j => τR (Ω.rightHalfEdge ⟨w, j⟩))) *
            (∏ e : E, N (τR e) (σ e)) := by
    intro σ
    simp only [tensorActRow]
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv eR _ _ fun z => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun w _ => ?_
      congr 1
      funext j
      rw [heR_apply]
    · rw [← Fintype.prod_sigma']
      refine Fintype.prod_equiv Ω.rightHalfEdge _ _ fun ⟨w, j⟩ => ?_
      rw [heR_apply]
  -- Swap sums and contract `∑ σ, ∏ e, N (τR e) (σ e) * M (σ e) (τL e) = δ(τR, τL)`.
  dsimp only [holant, holographicTransform]
  simp_rw [hL, hR, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ τL : E → D, ∑ τR : E → D,
      (∏ u : U, Ω.leftSig u (fun i => τL (Ω.leftHalfEdge ⟨u, i⟩))) *
        (∏ w : W, Ω.rightSig w (fun j => τR (Ω.rightHalfEdge ⟨w, j⟩))) *
        (∑ σ : E → D, ∏ e : E, N (τR e) (σ e) * M (σ e) (τL e))
  · refine Finset.sum_congr rfl fun τL _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τR _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  · refine Finset.sum_congr rfl fun τL _ => ?_
    have hinner : ∀ τR : E → D,
        (∑ σ : E → D, ∏ e : E, N (τR e) (σ e) * M (σ e) (τL e)) =
          if τR = τL then 1 else 0 := by
      intro τR
      rw [← Fintype.prod_sum (fun e d => N (τR e) d * M d (τL e))]
      have hentry : ∀ e : E, (∑ d : D, N (τR e) d * M d (τL e)) =
          if τR e = τL e then 1 else 0 := fun e => by
        have h := congrFun (congrFun hNM (τR e)) (τL e)
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      simp only [hentry, Finset.prod_boole]
      convert if_congr
        (⟨fun h => funext fun e => h e (Finset.mem_univ e),
          fun h e _ => congrFun h e⟩ :
          (∀ e ∈ (Finset.univ : Finset E), τR e = τL e) ↔ τR = τL) rfl rfl
    simp [hinner]

/-- **Valiant's Holant Theorem** (commutative ring form with nonsingular matrix `M`): for any
matrix `M : Matrix D D K` with unit determinant, transforming left signatures by `M^{⊗ k}` and
right signatures by `(M⁻¹)^{⊗ d}` preserves `Holant(Ω)`. -/
theorem holant_holographicTransform_inv [CommRing K] [DecidableEq D] [Fintype U] [Fintype W]
    [Fintype E] [DecidableEq E] [Fintype D] (Ω : BipartiteSignatureGrid D K U W E)
    (M : Matrix D D K) (hM : IsUnit M.det) :
    (Ω.holographicTransform M M⁻¹).holant = Ω.holant :=
  Ω.holant_holographicTransform (Matrix.nonsing_inv_mul M hM)

/-- **Valiant's Holant Theorem** (field form): over any field `K`, any invertible matrix `M`
(`M.det ≠ 0`) defines an exact partition-function-preserving holographic basis transformation. -/
theorem holant_holographicTransform_field [Field K] [DecidableEq D] [Fintype U] [Fintype W]
    [Fintype E] [DecidableEq E] [Fintype D] (Ω : BipartiteSignatureGrid D K U W E)
    (M : Matrix D D K) (hM : M.det ≠ 0) :
    (Ω.holographicTransform M M⁻¹).holant = Ω.holant :=
  Ω.holant_holographicTransform_inv M (isUnit_iff_ne_zero.mpr hM)

end BipartiteSignatureGrid

namespace HalfEdgeGrid

variable {D K V E : Type*}

/-- Transform every vertex signature of a multigraph grid by `M^{⊗ k}`. -/
def transform [CommSemiring K] [Fintype D] (G : HalfEdgeGrid D K V E) (M : Matrix D D K) :
    HalfEdgeGrid D K V E where
  arity := G.arity
  halfEdge := G.halfEdge
  sig v := tensorAct M (G.sig v)

/-- **Orthogonal Holant invariance on general multigraphs**: if `M` is orthogonal (`Mᵀ * M = 1`
and `M * Mᵀ = 1`), transforming every vertex signature by `M^{⊗ k}` preserves the Holant partition
function of any multigraph signature grid (with arbitrary parallel edges and self-loops). -/
theorem holant_orthogonalTransform [CommSemiring K] [DecidableEq D] [Fintype V] [Fintype E]
    [DecidableEq E] [Fintype D] (G : HalfEdgeGrid D K V E) {M : Matrix D D K}
    (hTM : Mᵀ * M = 1) (hMT : M * Mᵀ = 1) :
    (G.transform M).holant = G.holant := by
  rw [← holant_subdivide (G.transform M), ← holant_subdivide G]
  have heq : (G.transform M).subdivide = G.subdivide.holographicTransform M Mᵀ := by
    have hright : tensorActRow (eqSig (D := D) (K := K) 2) Mᵀ = eqSig 2 := by
      rw [tensorActRow_eqSig_two, Matrix.transpose_transpose, hMT]
      funext x
      simp only [matrixSig, Matrix.one_apply, eqSig]
      exact if_congr
        ⟨fun h i j => by fin_cases i <;> fin_cases j <;> simp [h],
         fun h => h 0 1⟩ rfl rfl
    simp [subdivide, transform, BipartiteSignatureGrid.holographicTransform, hright]
  rw [heq]
  exact G.subdivide.holant_holographicTransform hTM

end HalfEdgeGrid

/-! ### Hadamard holographic transformation of equality to parity -/

/-- Over any commutative ring `K`, the Hadamard matrix transforms the `k`-ary Boolean equality
signature `=_k` (`k ≥ 1`) to `2 • EVEN_k`. -/
theorem tensorAct_hadamard_eqSig {K : Type*} [CommRing K] {k : ℕ} (hk : 1 ≤ k) :
    tensorAct (hadamardMatrix (K := K)) (eqSig (D := Bool) (K := K) k) =
      fun x => (2 : K) * evenParitySig k x := by
  funext x
  simp only [tensorAct, eqSig, evenParitySig]
  let cF : Fin k → Bool := fun _ => false
  let cT : Fin k → Bool := fun _ => true
  have hconst : ∀ y : Fin k → Bool,
      (if ∀ i j : Fin k, y i = y j then (1 : K) else 0) =
        if y = cF then 1 else if y = cT then 1 else 0 := by
    intro y
    by_cases h₁ : ∀ i j : Fin k, y i = y j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁)]
      have i0 : Fin k := ⟨0, hk⟩
      cases h0 : y i0
      · have hyF : y = cF := funext fun i => (h₁ i i0).trans h0
        simp [hyF]
      · have hyT : y = cT := funext fun i => (h₁ i i0).trans h0
        by_cases hyF : y = cF
        · simp [hyF]
        · simp [hyT]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁)]
      have hneF : y ≠ cF := fun h => h₁ fun _ _ => by simp [h, cF]
      have hneT : y ≠ cT := fun h => h₁ fun _ _ => by simp [h, cT]
      simp only [hneF, hneT, ↓reduceIte]
  have hne : cF ≠ cT := by
    intro h
    have := congrFun h ⟨0, hk⟩
    simp [cF, cT] at this
  have hsum :
      (∑ y : Fin k → Bool, (∏ i : Fin k, hadamardMatrix (K := K) (x i) (y i)) *
          (if ∀ i j : Fin k, y i = y j then (1 : K) else 0)) =
        (∏ i : Fin k, hadamardMatrix (K := K) (x i) false) +
          (∏ i : Fin k, hadamardMatrix (K := K) (x i) true) := by
    simp only [hconst, mul_ite, mul_one, mul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cF)]
    simp only [↓reduceIte]
    congr 1
    rw [Finset.sum_eq_single cT]
    · simp [hne.symm, cT]
    · intro y hy hyT
      have hyF : y ≠ cF := Finset.ne_of_mem_erase hy
      simp [hyF, hyT]
    · intro hmem
      exact (hmem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ cT⟩)).elim
  rw [hsum]
  have hfalse : (∏ i : Fin k, hadamardMatrix (K := K) (x i) false) = 1 := by
    simp [hadamardMatrix]
  have htrue : (∏ i : Fin k, hadamardMatrix (K := K) (x i) true) =
      (-1 : K) ^ hammingWeight x := by
    have hentry : ∀ i : Fin k,
        hadamardMatrix (K := K) (x i) true = if x i = true then (-1 : K) else 1 := by
      intro i
      cases x i <;> simp [hadamardMatrix]
    simp only [hentry, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      hammingWeight]
  rw [hfalse, htrue]
  split_ifs with hev
  · rw [hev.neg_one_pow]
    ring
  · have hodd : Odd (hammingWeight x) := Nat.not_even_iff_odd.mp hev
    rw [hodd.neg_one_pow]
    ring

/-- **Hadamard equality-to-parity holographic reduction**: over any field `K` of characteristic not
`2`, a bipartite Holant grid whose left signatures are equality signatures `=_k` (with `k ≥ 1`)
has the exact same partition function as the grid with left signatures `2 • EVEN_k` and right
signatures transformed by `(2⁻¹ • H)^{⊗ d}`. -/
theorem BipartiteSignatureGrid.holant_hadamard_eq_to_evenParity {K U W E : Type*} [Field K]
    [Fintype U] [Fintype W] [Fintype E] [DecidableEq E] (h2 : (2 : K) ≠ 0)
    (Ω : BipartiteSignatureGrid Bool K U W E)
    (harity : ∀ u : U, 1 ≤ Ω.leftArity u)
    (hleft : ∀ u : U, Ω.leftSig u = eqSig (Ω.leftArity u)) :
    Ω.holant =
      ({ leftArity := Ω.leftArity
         rightArity := Ω.rightArity
         leftHalfEdge := Ω.leftHalfEdge
         rightHalfEdge := Ω.rightHalfEdge
         leftSig := fun u x => (2 : K) * evenParitySig (Ω.leftArity u) x
         rightSig := fun w => tensorActRow (Ω.rightSig w) ((2⁻¹ : K) • hadamardMatrix) } :
        BipartiteSignatureGrid Bool K U W E).holant := by
  have hval := Ω.holant_holographicTransform (hadamardMatrix_mul_inv_smul h2)
  rw [← hval]
  congr 1
  simp only [BipartiteSignatureGrid.holographicTransform]
  congr 1
  funext u
  rw [hleft u, tensorAct_hadamard_eqSig (harity u)]

end Cslib.Complexity.Holant
