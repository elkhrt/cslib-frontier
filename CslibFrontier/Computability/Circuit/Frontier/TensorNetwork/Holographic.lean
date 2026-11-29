module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Holographic Transformations and Signature Grids for Tensor Networks

This module defines finite-arity **signature grids** over `Cslib.Circuits.Frontier.Multigraph`
and establishes **Valiant's Holant theorem** together with **edge-subdivision invariance** and
**orthogonal holographic invariance** over arbitrary commutative semirings and finite alphabets.

## Main definitions

* `Cslib.Circuits.Frontier.Signature`: arity-`k` vertex tensor `(Fin k → D) → R`.
* `Cslib.Circuits.Frontier.matAction` / `rowMatAction`: Kronecker matrix actions `T^{⊗k} F` and
  `F T^{⊗k}` on signatures.
* `Cslib.Circuits.Frontier.eqSignature`: binary equality signature `(=₂)`.
* `Cslib.Circuits.Frontier.SignatureGrid`: multigraph with per-vertex port bijections and
  ordered signatures, inducing a `Cslib.Circuits.Frontier.TensorNetwork`.
* `Cslib.Circuits.Frontier.BipartiteSignatureGrid`: two-sided signature grid with
  `holographicTransform` and `SignatureGrid.subdivide`.

## Main results

* `Cslib.Circuits.Frontier.matAction_mul`, `matAction_tensorPow`, `isSymmetric_matAction`:
  functoriality of Kronecker actions.
* `Cslib.Circuits.Frontier.valiant_holant_theorem`: transforming the `true` side by `rowMatAction`
  and the `false` side by a complementary `matAction` preserves `Holant` whenever `T * Tinv = 1`.
* `Cslib.Circuits.Frontier.SignatureGrid.holant_subdivide`: inserting binary equality vertices
  along every edge preserves `Holant`.
* `Cslib.Circuits.Frontier.orthogonal_holant_invariant`: applying an invertible orthogonal matrix
  (`Tᵀ * T = 1` and `T * Tᵀ = 1`) at all vertices preserves `Holant` on arbitrary signature grids.
-/

public section

namespace Cslib.Circuits.Frontier

open Finset
open scoped Matrix

/-! ### Signatures and Kronecker Matrix Actions -/

/-- An arity-`k` signature over alphabet `D` taking values in `R`. -/
abbrev Signature (D R : Type*) (k : ℕ) : Type _ := (Fin k → D) → R

/-- A signature is symmetric if it is invariant under permutations of its arguments. -/
@[expose] def IsSymmetric {D R : Type*} {k : ℕ} (F : Signature D R k) : Prop :=
  ∀ σ : Equiv.Perm (Fin k), ∀ x : Fin k → D, F (x ∘ σ) = F x

/-- The `k`-fold tensor power `u^{⊗k}` of a vector `u : D → R`. -/
@[expose] def tensorPow {D R : Type*} [CommSemiring R] (u : D → R) (k : ℕ) : Signature D R k :=
  fun x => ∏ i : Fin k, u (x i)

/-- A signature is degenerate if it factors as a tensor product of unary vectors. -/
@[expose] def IsDegenerate {D R : Type*} [CommSemiring R] {k : ℕ} (F : Signature D R k) : Prop :=
  ∃ u : Fin k → (D → R), F = fun x => ∏ i : Fin k, u i (x i)

/-- The binary equality signature `(=₂)` on `D`. -/
@[expose] def eqSignature (D R : Type*) [DecidableEq D] [Zero R] [One R] : Signature D R 2 :=
  fun x => if x 0 = x 1 then 1 else 0

/-- Column-vector Kronecker matrix action `(T^{⊗k} F)(x) = ∑ y, (∏ i, T (x i) (y i)) * F y`. -/
@[expose] def matAction {D R : Type*} [Fintype D] [CommSemiring R] {k : ℕ}
    (T : Matrix D D R) (F : Signature D R k) : Signature D R k :=
  fun x => ∑ y : Fin k → D, (∏ i : Fin k, T (x i) (y i)) * F y

/-- Row-vector Kronecker matrix action `(F T^{⊗k})(y) = ∑ x, F x * (∏ i, T (x i) (y i))`. -/
@[expose] def rowMatAction {D R : Type*} [Fintype D] [CommSemiring R] {k : ℕ}
    (F : Signature D R k) (T : Matrix D D R) : Signature D R k :=
  fun y => ∑ x : Fin k → D, F x * (∏ i : Fin k, T (x i) (y i))

/-- View a binary signature `G` on `D` as a `D × D` matrix. -/
@[expose] def binaryMatrix {D R : Type*} (G : Signature D R 2) : Matrix D D R :=
  fun i j => G ![i, j]

/-- View a `D × D` matrix `M` as a binary signature on `D`. -/
@[expose] def matrixSignature {D R : Type*} (M : Matrix D D R) : Signature D R 2 :=
  fun x => M (x 0) (x 1)

@[simp]
theorem binaryMatrix_matrixSignature {D R : Type*} (M : Matrix D D R) :
    binaryMatrix (matrixSignature M) = M := by
  ext i j
  simp [binaryMatrix, matrixSignature]

@[simp]
theorem matrixSignature_binaryMatrix {D R : Type*} (G : Signature D R 2) :
    matrixSignature (binaryMatrix G) = G := by
  ext x
  simp only [matrixSignature, binaryMatrix]
  congr 1
  ext t
  fin_cases t <;> rfl

section MatrixActionLaws

variable {D R : Type*} [Fintype D] [CommSemiring R]

@[simp]
theorem matAction_one [DecidableEq D] {k : ℕ} (F : Signature D R k) :
    matAction (1 : Matrix D D R) F = F := by
  ext x
  simp only [matAction]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    have hne : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hy (funext fun i => (h i).symm)
    obtain ⟨i, hi⟩ := hne
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

theorem matAction_mul {k : ℕ} (A B : Matrix D D R) (F : Signature D R k) :
    matAction (A * B) F = matAction A (matAction B F) := by
  ext x
  calc matAction (A * B) F x
      = ∑ z : Fin k → D, (∏ i, ∑ y : D, A (x i) y * B y (z i)) * F z := by
          simp only [matAction, Matrix.mul_apply]
    _ = ∑ z : Fin k → D, (∑ y : Fin k → D, ∏ i, A (x i) (y i) * B (y i) (z i)) * F z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Fintype.prod_sum (fun i d => A (x i) d * B d (z i))]
    _ = ∑ y : Fin k → D, ∑ z : Fin k → D,
          (∏ i, A (x i) (y i)) * ((∏ i, B (y i) (z i)) * F z) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.prod_mul_distrib, mul_assoc]
    _ = matAction A (matAction B F) x := by
          simp only [matAction, Finset.mul_sum]

theorem matAction_transpose_eq_rowMatAction {k : ℕ} (T : Matrix D D R) (F : Signature D R k) :
    matAction Tᵀ F = rowMatAction F T := by
  ext x
  simp only [matAction, rowMatAction, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun y _ => mul_comm _ _

theorem matAction_tensorPow {k : ℕ} (T : Matrix D D R) (u : D → R) :
    matAction T (tensorPow u k) = tensorPow (T *ᵥ u) k := by
  ext x
  simp only [matAction, tensorPow, Matrix.mulVec, dotProduct]
  calc (∑ y : Fin k → D, (∏ i, T (x i) (y i)) * ∏ i, u (y i))
      = ∑ y : Fin k → D, ∏ i, T (x i) (y i) * u (y i) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.prod_mul_distrib]
    _ = ∏ i, ∑ d : D, T (x i) d * u d := (Fintype.prod_sum (fun i d => T (x i) d * u d)).symm

theorem matAction_add {k : ℕ} (T : Matrix D D R) (F G : Signature D R k) :
    matAction T (F + G) = matAction T F + matAction T G := by
  ext x
  simp [matAction, mul_add, Finset.sum_add_distrib]

theorem matAction_smul {k : ℕ} (T : Matrix D D R) (c : R) (F : Signature D R k) :
    matAction T (fun x => c * F x) = fun x => c * matAction T F x := by
  ext x
  simp only [matAction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem isSymmetric_matAction {k : ℕ} (T : Matrix D D R) {F : Signature D R k}
    (hF : IsSymmetric F) : IsSymmetric (matAction T F) := by
  intro σ x
  simp only [matAction]
  refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ => D) σ) _ _ fun y => ?_
  have h1 : (∏ i : Fin k, T ((x ∘ σ) i) (y i)) =
      ∏ i : Fin k, T (x i) ((Equiv.piCongrLeft' (fun _ => D) σ y) i) := by
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    simp [Equiv.piCongrLeft'_apply]
  have h2 : F y = F (Equiv.piCongrLeft' (fun _ => D) σ y) := by
    have hcomp : y = (Equiv.piCongrLeft' (fun _ => D) σ y) ∘ σ := by
      ext i
      simp [Equiv.piCongrLeft'_apply]
    conv_lhs => rw [hcomp]
    exact hF σ _
  rw [h1, h2]

theorem matAction_eqSignature_of_mul_transpose_eq_one [DecidableEq D] {T : Matrix D D R}
    (hT : T * Tᵀ = 1) : matAction T (eqSignature D R) = eqSignature D R := by
  ext x
  simp only [matAction, eqSignature]
  let e2 : (Fin 2 → D) ≃ D × D :=
    { toFun := fun y => (y 0, y 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun y => by ext i; fin_cases i <;> rfl
      right_inv := fun p => rfl }
  have he2 : ∀ p : D × D, e2.symm p = ![p.1, p.2] := fun _ => rfl
  calc (∑ y : Fin 2 → D, (∏ i : Fin 2, T (x i) (y i)) * (if y 0 = y 1 then (1 : R) else 0))
      = ∑ d : D, T (x 0) d * T (x 1) d := by
          rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
          simp only [he2, Fin.prod_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.isValue]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_eq_single d]
          · simp
          · intro d' _ hd'
            simp [hd']
          · intro hd
            exact absurd (Finset.mem_univ d) hd
    _ = (T * Tᵀ) (x 0) (x 1) := by
          simp [Matrix.mul_apply, Matrix.transpose_apply]
    _ = if x 0 = x 1 then 1 else 0 := by
          rw [hT, Matrix.one_apply]

end MatrixActionLaws

/-! ### Signature Grids and Holant Contraction -/

/-- A signature grid over a multigraph, assigning ordered port bijections and finite-arity
signatures to every vertex. -/
structure SignatureGrid (R D V E : Type*) extends Multigraph V E where
  /-- Degree (arity) at each vertex. -/
  deg : V → ℕ
  /-- Ordered assignment of incident half-edges (`src` or `tgt`) to ports at vertex `v`. -/
  portEquiv : ∀ v : V, Fin (deg v) ≃ ({e : E // src e = v} ⊕ {e : E // tgt e = v})
  /-- Signature assigned to vertex `v`. -/
  sig : ∀ v : V, Signature D R (deg v)

namespace SignatureGrid

/-- Underlying edge of an incident half-edge at vertex `v`. -/
@[expose] def incEdge {R D V E : Type*} (Ω : SignatureGrid R D V E) {v : V} :
    ({e : E // Ω.src e = v} ⊕ {e : E // Ω.tgt e = v}) → E
  | .inl e => e.1
  | .inr e => e.1

/-- Convert a signature grid into a `TensorNetwork`. -/
@[expose] def toTensorNetwork {R D V E : Type*} (Ω : SignatureGrid R D V E) :
    TensorNetwork R D V E where
  src := Ω.src
  tgt := Ω.tgt
  tensor v x := Ω.sig v (fun i => x (Ω.incEdge (Ω.portEquiv v i)))
  tensor_congr v x y h := by
    congr 1
    ext i
    apply h
    cases hp : Ω.portEquiv v i with
    | inl e => exact Or.inl e.2
    | inr e => exact Or.inr e.2

/-- The Holant value (tensor network contraction) of a signature grid `Ω`. -/
@[expose] def holant {R D V E : Type*} [CommSemiring R] [Fintype D] [Fintype V] [Fintype E]
    [DecidableEq E] (Ω : SignatureGrid R D V E) : R :=
  Ω.toTensorNetwork.contraction

end SignatureGrid

/-- A bipartite signature grid with `src` on side `true` and `tgt` on side `false`. -/
structure BipartiteSignatureGrid (R D V E : Type*) extends SignatureGrid R D V E where
  /-- Side of each vertex (`true` for row side, `false` for column side). -/
  side : V → Bool
  /-- Every edge starts on the `true` side. -/
  side_src : ∀ e : E, side (src e) = true
  /-- Every edge ends on the `false` side. -/
  side_tgt : ∀ e : E, side (tgt e) = false

section ValiantHolantTheorem

variable {R D V E : Type*}

/-- Transform a bipartite signature grid by applying `rowMatAction · T` on the `true` side and
`matAction Tinv ·` on the `false` side. -/
@[expose] def BipartiteSignatureGrid.holographicTransform [Fintype D] [CommSemiring R]
    (Ω : BipartiteSignatureGrid R D V E)
    (T Tinv : Matrix D D R) : BipartiteSignatureGrid R D V E where
  src := Ω.src
  tgt := Ω.tgt
  deg := Ω.deg
  portEquiv := Ω.portEquiv
  sig v := if Ω.side v then rowMatAction (Ω.sig v) T else matAction Tinv (Ω.sig v)
  side := Ω.side
  side_src := Ω.side_src
  side_tgt := Ω.side_tgt

private lemma incEdge_portEquiv_src_false {Ω : BipartiteSignatureGrid R D V E}
    {v : V} (hv : Ω.side v = true) (i : Fin (Ω.deg v))
    {e : E} {ht : Ω.tgt e = v} (_he : Ω.portEquiv v i = .inr ⟨e, ht⟩) : False := by
  have hst := Ω.side_tgt e
  rw [ht, hv] at hst
  exact Bool.noConfusion hst

private lemma incEdge_portEquiv_tgt_false {Ω : BipartiteSignatureGrid R D V E}
    {v : V} (hv : Ω.side v = false) (i : Fin (Ω.deg v))
    {e : E} {hs : Ω.src e = v} (_he : Ω.portEquiv v i = .inl ⟨e, hs⟩) : False := by
  have hst := Ω.side_src e
  rw [hs, hv] at hst
  exact Bool.noConfusion hst

private noncomputable def bipartiteTruePortEquivEdge (Ω : BipartiteSignatureGrid R D V E) :
    (Σ v : {v : V // Ω.side v = true}, Fin (Ω.deg v.1)) ≃ E where
  toFun p := Ω.incEdge (Ω.portEquiv p.1.1 p.2)
  invFun e :=
    ⟨⟨Ω.src e, Ω.side_src e⟩, (Ω.portEquiv (Ω.src e)).symm (.inl ⟨e, rfl⟩)⟩
  left_inv p := by
    have hinj : Function.Injective (fun q : (Σ v : {v : V // Ω.side v = true}, Fin (Ω.deg v.1)) =>
        Ω.incEdge (Ω.portEquiv q.1.1 q.2)) := by
      rintro ⟨⟨v₁, hv₁⟩, i₁⟩ ⟨⟨v₂, hv₂⟩, i₂⟩ h
      cases hp1 : Ω.portEquiv v₁ i₁ with
      | inr e1 => exact absurd hp1 (incEdge_portEquiv_src_false hv₁ i₁)
      | inl e1 =>
        cases hp2 : Ω.portEquiv v₂ i₂ with
        | inr e2 => exact absurd hp2 (incEdge_portEquiv_src_false hv₂ i₂)
        | inl e2 =>
          rcases e1 with ⟨e1, he1⟩
          rcases e2 with ⟨e2, he2⟩
          simp only [SignatureGrid.incEdge, hp1, hp2] at h
          subst h
          have hv : v₁ = v₂ := he1.symm.trans he2
          subst hv
          have hi : i₁ = i₂ := (Ω.portEquiv _).injective (hp1.trans hp2.symm)
          subst hi
          rfl
    apply hinj
    dsimp only
    rw [Equiv.apply_symm_apply]
    rfl
  right_inv e := by
    simp [SignatureGrid.incEdge]

private noncomputable def bipartiteFalsePortEquivEdge (Ω : BipartiteSignatureGrid R D V E) :
    (Σ v : {v : V // Ω.side v = false}, Fin (Ω.deg v.1)) ≃ E where
  toFun p := Ω.incEdge (Ω.portEquiv p.1.1 p.2)
  invFun e :=
    ⟨⟨Ω.tgt e, Ω.side_tgt e⟩, (Ω.portEquiv (Ω.tgt e)).symm (.inr ⟨e, rfl⟩)⟩
  left_inv p := by
    have hinj : Function.Injective (fun q : (Σ v : {v : V // Ω.side v = false}, Fin (Ω.deg v.1)) =>
        Ω.incEdge (Ω.portEquiv q.1.1 q.2)) := by
      rintro ⟨⟨v₁, hv₁⟩, i₁⟩ ⟨⟨v₂, hv₂⟩, i₂⟩ h
      cases hp1 : Ω.portEquiv v₁ i₁ with
      | inl e1 => exact absurd hp1 (incEdge_portEquiv_tgt_false hv₁ i₁)
      | inr e1 =>
        cases hp2 : Ω.portEquiv v₂ i₂ with
        | inl e2 => exact absurd hp2 (incEdge_portEquiv_tgt_false hv₂ i₂)
        | inr e2 =>
          rcases e1 with ⟨e1, he1⟩
          rcases e2 with ⟨e2, he2⟩
          simp only [SignatureGrid.incEdge, hp1, hp2] at h
          subst h
          have hv : v₁ = v₂ := he1.symm.trans he2
          subst hv
          have hi : i₁ = i₂ := (Ω.portEquiv _).injective (hp1.trans hp2.symm)
          subst hi
          rfl
    apply hinj
    dsimp only
    rw [Equiv.apply_symm_apply]
    rfl
  right_inv e := by
    simp [SignatureGrid.incEdge]

private lemma holant_holographicTransform_term [Fintype D] [CommSemiring R]
    (Ω : BipartiteSignatureGrid R D V E)
    (T Tinv : Matrix D D R) (σ : E → D) (v : V) :
    (Ω.holographicTransform T Tinv).toSignatureGrid.sig v
      (fun i => σ ((Ω.holographicTransform T Tinv).toSignatureGrid.incEdge
        ((Ω.holographicTransform T Tinv).toSignatureGrid.portEquiv v i))) =
    (if Ω.side v then rowMatAction (Ω.sig v) T else matAction Tinv (Ω.sig v))
      (fun i => σ (Ω.incEdge (Ω.portEquiv v i))) := by
  have hin : (fun i : Fin ((Ω.holographicTransform T Tinv).toSignatureGrid.deg v) =>
      σ ((Ω.holographicTransform T Tinv).toSignatureGrid.incEdge
        ((Ω.holographicTransform T Tinv).toSignatureGrid.portEquiv v i))) =
      fun i : Fin (Ω.deg v) => σ (Ω.incEdge (Ω.portEquiv v i)) := by
    ext i
    dsimp [BipartiteSignatureGrid.holographicTransform, SignatureGrid.incEdge]
    cases Ω.portEquiv v i <;> rfl
  change (if Ω.side v then rowMatAction (Ω.sig v) T else matAction Tinv (Ω.sig v)) _ = _
  rw [hin]

/-- **Valiant's Holant Theorem**: On any bipartite signature grid `Ω`, if `T * Tinv = 1`, then
the Holant of the holographic transform `(Ω.holographicTransform T Tinv)` equals `Ω.holant`. -/
theorem valiant_holant_theorem [CommSemiring R] [Fintype D] [Fintype V] [Fintype E]
    [DecidableEq E] [DecidableEq D]
    (Ω : BipartiteSignatureGrid R D V E) (T Tinv : Matrix D D R)
    (hT : T * Tinv = 1) :
    (Ω.holographicTransform T Tinv).toSignatureGrid.holant = Ω.toSignatureGrid.holant := by
  classical
  let eSrc := bipartiteTruePortEquivEdge Ω
  let eTgt := bipartiteFalsePortEquivEdge Ω
  let TrueV := {v : V // Ω.side v = true}
  let FalseV := {v : V // Ω.side v = false}
  let eFalse : {x : V // ¬ Ω.side x = true} ≃ FalseV :=
    { toFun := fun ⟨v, hv⟩ => ⟨v, Bool.eq_false_iff.mpr hv⟩
      invFun := fun ⟨v, hv⟩ => ⟨v, Bool.eq_false_iff.mp hv⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have heq_f : (Ω.holographicTransform T Tinv).toSignatureGrid.holant =
      ∑ τ : E → D,
        (∏ u : TrueV, ∑ x : Fin (Ω.deg u.1) → D,
          Ω.sig u.1 x * ∏ i, T (x i) (τ (eSrc ⟨u, i⟩))) *
        (∏ v : FalseV, ∑ y : Fin (Ω.deg v.1) → D,
          (∏ j, Tinv (τ (eTgt ⟨v, j⟩)) (y j)) * Ω.sig v.1 y) := by
    simp only [SignatureGrid.holant, TensorNetwork.contraction,
      SignatureGrid.toTensorNetwork]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp_rw [holant_holographicTransform_term]
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : V => Ω.side v = true)
      (fun v => (if Ω.side v then rowMatAction (Ω.sig v) T else matAction Tinv (Ω.sig v))
        (fun i => τ (Ω.incEdge (Ω.portEquiv v i))))]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Fintype.prod_congr _ _ fun u => ?_
      simp only [u.2, ↓reduceIte, rowMatAction]
      rfl
    · refine Fintype.prod_equiv eFalse _ _ fun v => ?_
      simp only [v.2]
      rfl
  have heq_f2 :
      (∑ τ : E → D,
        (∏ u : TrueV, ∑ x : Fin (Ω.deg u.1) → D,
          Ω.sig u.1 x * ∏ i, T (x i) (τ (eSrc ⟨u, i⟩))) *
        (∏ v : FalseV, ∑ y : Fin (Ω.deg v.1) → D,
          (∏ j, Tinv (τ (eTgt ⟨v, j⟩)) (y j)) * Ω.sig v.1 y)) =
      ∑ τ : E → D,
        (∑ x : ∀ u : TrueV, Fin (Ω.deg u.1) → D,
          (∏ u : TrueV, Ω.sig u.1 (x u)) *
          ∏ u : TrueV, ∏ i : Fin (Ω.deg u.1), T (x u i) (τ (eSrc ⟨u, i⟩))) *
        (∑ y : ∀ v : FalseV, Fin (Ω.deg v.1) → D,
          (∏ v : FalseV, ∏ j : Fin (Ω.deg v.1), Tinv (τ (eTgt ⟨v, j⟩)) (y v j)) *
          ∏ v : FalseV, Ω.sig v.1 (y v)) := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [Fintype.prod_sum (fun (u : TrueV) (x : Fin (Ω.deg u.1) → D) =>
          Ω.sig u.1 x * ∏ i, T (x i) (τ (eSrc ⟨u, i⟩)))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.prod_mul_distrib]
    · rw [Fintype.prod_sum (fun (v : FalseV) (y : Fin (Ω.deg v.1) → D) =>
          (∏ j, Tinv (τ (eTgt ⟨v, j⟩)) (y j)) * Ω.sig v.1 y)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.prod_mul_distrib]
  rw [heq_f, heq_f2]
  calc
    (∑ τ : E → D,
        (∑ x : ∀ u : TrueV, Fin (Ω.deg u.1) → D,
          (∏ u : TrueV, Ω.sig u.1 (x u)) *
          ∏ u : TrueV, ∏ i : Fin (Ω.deg u.1), T (x u i) (τ (eSrc ⟨u, i⟩))) *
        (∑ y : ∀ v : FalseV, Fin (Ω.deg v.1) → D,
          (∏ v : FalseV, ∏ j : Fin (Ω.deg v.1), Tinv (τ (eTgt ⟨v, j⟩)) (y v j)) *
          ∏ v : FalseV, Ω.sig v.1 (y v)))
      = ∑ x : ∀ u : TrueV, Fin (Ω.deg u.1) → D,
        ∑ y : ∀ v : FalseV, Fin (Ω.deg v.1) → D,
          (∏ u : TrueV, Ω.sig u.1 (x u)) * (∏ v : FalseV, Ω.sig v.1 (y v)) *
          ∑ τ : E → D,
            (∏ u : TrueV, ∏ i : Fin (Ω.deg u.1), T (x u i) (τ (eSrc ⟨u, i⟩))) *
            (∏ v : FalseV, ∏ j : Fin (Ω.deg v.1), Tinv (τ (eTgt ⟨v, j⟩)) (y v j)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun τ _ => ?_
          ring
    _ = ∑ x : ∀ u : TrueV, Fin (Ω.deg u.1) → D,
        ∑ y : ∀ v : FalseV, Fin (Ω.deg v.1) → D,
          (∏ u : TrueV, Ω.sig u.1 (x u)) * (∏ v : FalseV, Ω.sig v.1 (y v)) *
          ∏ e : E, (T * Tinv) (x (eSrc.symm e).1 (eSrc.symm e).2)
                               (y (eTgt.symm e).1 (eTgt.symm e).2) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          congr 1
          have hTprod : ∀ τ : E → D,
              (∏ u : TrueV, ∏ i : Fin (Ω.deg u.1), T (x u i) (τ (eSrc ⟨u, i⟩))) =
              ∏ e : E, T (x (eSrc.symm e).1 (eSrc.symm e).2) (τ e) := by
            intro τ
            rw [← Fintype.prod_sigma', ← Fintype.prod_equiv eSrc]
            intro ⟨u, i⟩
            have hleft : eSrc.symm (eSrc ⟨u, i⟩) = ⟨u, i⟩ := eSrc.symm_apply_apply _
            rw [hleft]
          have hTinvprod : ∀ τ : E → D,
              (∏ v : FalseV, ∏ j : Fin (Ω.deg v.1), Tinv (τ (eTgt ⟨v, j⟩)) (y v j)) =
              ∏ e : E, Tinv (τ e) (y (eTgt.symm e).1 (eTgt.symm e).2) := by
            intro τ
            rw [← Fintype.prod_sigma', ← Fintype.prod_equiv eTgt]
            intro ⟨v, j⟩
            have hleft : eTgt.symm (eTgt ⟨v, j⟩) = ⟨v, j⟩ := eTgt.symm_apply_apply _
            rw [hleft]
          simp_rw [hTprod, hTinvprod, ← Finset.prod_mul_distrib]
          rw [← Fintype.prod_sum (fun e d =>
            T (x (eSrc.symm e).1 (eSrc.symm e).2) d *
            Tinv d (y (eTgt.symm e).1 (eTgt.symm e).2))]
          refine Fintype.prod_congr _ _ fun e => ?_
          simp [Matrix.mul_apply]
    _ = ∑ x : ∀ u : TrueV, Fin (Ω.deg u.1) → D,
          (∏ u : TrueV, Ω.sig u.1 (x u)) *
          (∏ v : FalseV, Ω.sig v.1 (fun j => x (eSrc.symm (eTgt ⟨v, j⟩)).1
                                               (eSrc.symm (eTgt ⟨v, j⟩)).2)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          let yMatch : ∀ v : FalseV, Fin (Ω.deg v.1) → D :=
            fun v j => x (eSrc.symm (eTgt ⟨v, j⟩)).1 (eSrc.symm (eTgt ⟨v, j⟩)).2
          rw [Finset.sum_eq_single yMatch]
          · have h1 : (∏ e : E, (T * Tinv) (x (eSrc.symm e).1 (eSrc.symm e).2)
                (yMatch (eTgt.symm e).1 (eTgt.symm e).2)) = 1 := by
              refine Finset.prod_eq_one fun e _ => ?_
              have he_r : eTgt ⟨(eTgt.symm e).1, (eTgt.symm e).2⟩ = e := by
                have h_eta : (⟨(eTgt.symm e).1, (eTgt.symm e).2⟩ :
                    Σ v : FalseV, Fin (Ω.deg v.1)) = eTgt.symm e := rfl
                rw [h_eta]
                exact eTgt.apply_symm_apply e
              dsimp [yMatch]
              rw [he_r, hT, Matrix.one_apply_eq]
            rw [h1, mul_one]
          · intro y _ hy
            have hdiff : ∃ v j, x (eSrc.symm (eTgt ⟨v, j⟩)).1 (eSrc.symm (eTgt ⟨v, j⟩)).2 ≠
              y v j := by
              by_contra h
              push Not at h
              exact hy (funext fun v => funext fun j => (h v j).symm)
            obtain ⟨v, j, hvj⟩ := hdiff
            let e : E := eTgt ⟨v, j⟩
            have hzero : (T * Tinv) (x (eSrc.symm e).1 (eSrc.symm e).2)
                (y (eTgt.symm e).1 (eTgt.symm e).2) = 0 := by
              have hleft : eTgt.symm e = ⟨v, j⟩ := eTgt.symm_apply_apply _
              rw [hleft, hT, Matrix.one_apply_ne hvj]
            rw [Finset.prod_eq_zero (Finset.mem_univ e) hzero, mul_zero]
          · intro hy
            exact absurd (Finset.mem_univ yMatch) hy
    _ = Ω.toSignatureGrid.holant := by
          let xOf : (E → D) → (∀ u : TrueV, Fin (Ω.deg u.1) → D) :=
            fun σ u i => σ (eSrc ⟨u, i⟩)
          let σOf : (∀ u : TrueV, Fin (Ω.deg u.1) → D) → (E → D) :=
            fun x e => x (eSrc.symm e).1 (eSrc.symm e).2
          let eX : (∀ u : TrueV, Fin (Ω.deg u.1) → D) ≃ (E → D) :=
            { toFun := σOf
              invFun := xOf
              left_inv := fun x => by
                ext u i
                dsimp [xOf, σOf]
                rw [Equiv.symm_apply_apply]
              right_inv := fun σ => by
                ext e
                dsimp [xOf, σOf]
                have h_eta : (⟨(eSrc.symm e).1, (eSrc.symm e).2⟩ :
                    Σ u : TrueV, Fin (Ω.deg u.1)) = eSrc.symm e := rfl
                rw [h_eta, Equiv.apply_symm_apply] }
          rw [← Equiv.sum_comp eX.symm]
          simp only [SignatureGrid.holant, TensorNetwork.contraction,
            SignatureGrid.toTensorNetwork]
          refine Finset.sum_congr rfl fun σ _ => ?_
          let g : V → R := fun v => Ω.sig v (fun i => σ (Ω.incEdge (Ω.portEquiv v i)))
          change _ = ∏ v : V, g v
          rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : V => Ω.side v = true) g]
          let eFalse : FalseV ≃ {x : V // ¬ Ω.side x = true} :=
            { toFun := fun ⟨v, hv⟩ => ⟨v, by simp [hv]⟩
              invFun := fun ⟨v, hv⟩ => ⟨v, by cases h : Ω.side v <;> simp_all⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          refine congrArg₂ (· * ·)
            (Fintype.prod_congr _ _ fun u => congrArg (Ω.sig u.1) (funext fun i => ?_))
            ?_
          · dsimp [eX, xOf]
            rfl
          · rw [← Fintype.prod_equiv eFalse.symm _ _ (fun v => rfl)]
            refine Fintype.prod_congr _ _ fun v => ?_
            dsimp [g, eFalse, eX, xOf, eTgt, bipartiteFalsePortEquivEdge]
            congr 1; ext j
            have h_eta : (⟨(eSrc.symm (Ω.incEdge (Ω.portEquiv v.1 j))).1,
                (eSrc.symm (Ω.incEdge (Ω.portEquiv v.1 j))).2⟩ :
                Σ u : TrueV, Fin (Ω.deg u.1)) = eSrc.symm (Ω.incEdge (Ω.portEquiv v.1 j)) := rfl
            rw [h_eta, Equiv.apply_symm_apply]

end ValiantHolantTheorem

/-! ### Subdivision and Orthogonal Invariance -/

section SubdivideAndOrthogonal

variable {R D V E : Type*}

/-- Source vertex map for the subdivided signature grid. -/
abbrev SignatureGrid.subdivideSrc (Ω : SignatureGrid R D V E) : E ⊕ E → V ⊕ E
  | .inl e => .inl (Ω.src e)
  | .inr e => .inl (Ω.tgt e)

/-- Target vertex map for the subdivided signature grid. -/
abbrev SignatureGrid.subdivideTgt (E V : Type*) : E ⊕ E → V ⊕ E
  | .inl e => .inr e
  | .inr e => .inr e

/-- Port equivalence helper at original vertices in the subdivided grid. -/
@[expose] def SignatureGrid.subdivideInlEquiv (Ω : SignatureGrid R D V E) (v : V) :
    ({e : E // Ω.src e = v} ⊕ {e : E // Ω.tgt e = v}) ≃
      ({e : E ⊕ E // SignatureGrid.subdivideSrc Ω e = .inl v} ⊕
       {e : E ⊕ E // SignatureGrid.subdivideTgt E V e = .inl v}) where
  toFun
    | .inl e => .inl ⟨.inl e.1, congrArg Sum.inl e.2⟩
    | .inr e => .inl ⟨.inr e.1, congrArg Sum.inl e.2⟩
  invFun
    | .inl ⟨.inl e, h⟩ => .inl ⟨e, Sum.inl.inj h⟩
    | .inl ⟨.inr e, h⟩ => .inr ⟨e, Sum.inl.inj h⟩
    | .inr ⟨.inl _, h⟩ => absurd h Sum.inr_ne_inl
    | .inr ⟨.inr _, h⟩ => absurd h Sum.inr_ne_inl
  left_inv := by rintro (⟨e, h⟩ | ⟨e, h⟩) <;> rfl
  right_inv := by
    rintro (⟨e | e, h⟩ | ⟨e | e, h⟩)
    · rfl
    · rfl
    · exact absurd h Sum.inr_ne_inl
    · exact absurd h Sum.inr_ne_inl

/-- Subdivide every edge of a signature grid with an `eqSignature` (`=₂`) vertex. -/
@[expose] def SignatureGrid.subdivide [Zero R] [One R] [DecidableEq D]
    (Ω : SignatureGrid R D V E) : BipartiteSignatureGrid R D (V ⊕ E) (E ⊕ E) where
  src := SignatureGrid.subdivideSrc Ω
  tgt := SignatureGrid.subdivideTgt E V
  deg
    | .inl v => Ω.deg v
    | .inr _ => 2
  portEquiv
    | .inl v => (Ω.portEquiv v).trans (SignatureGrid.subdivideInlEquiv Ω v)
    | .inr e =>
      { toFun := fun i => if i = 0 then .inr ⟨.inl e, rfl⟩ else .inr ⟨.inr e, rfl⟩
        invFun := fun
          | .inl ⟨.inl _, h⟩ => absurd h Sum.inl_ne_inr
          | .inl ⟨.inr _, h⟩ => absurd h Sum.inl_ne_inr
          | .inr ⟨.inl _, _⟩ => 0
          | .inr ⟨.inr _, _⟩ => 1
        left_inv := fun i => by fin_cases i <;> simp
        right_inv := by
          rintro (⟨e' | e', h⟩ | ⟨e' | e', h⟩)
          · exact absurd h Sum.inl_ne_inr
          · exact absurd h Sum.inl_ne_inr
          · cases Sum.inr.inj h; simp
          · cases Sum.inr.inj h; simp }
  sig
    | .inl v => Ω.sig v
    | .inr _ => eqSignature D R
  side := Sum.isLeft
  side_src := by rintro (e | e) <;> rfl
  side_tgt := by rintro (e | e) <;> rfl

/-- Transform every vertex signature of a grid by `matAction T`. -/
@[expose] def SignatureGrid.mapMatrix [Fintype D] [CommSemiring R] (T : Matrix D D R)
    (Ω : SignatureGrid R D V E) : SignatureGrid R D V E where
  src := Ω.src
  tgt := Ω.tgt
  deg := Ω.deg
  portEquiv := Ω.portEquiv
  sig v := matAction T (Ω.sig v)

private lemma incEdge_subdivide_inl [Zero R] [One R] [DecidableEq D]
    (Ω : SignatureGrid R D V E) (v : V) (i : Fin (Ω.deg v)) :
    Ω.subdivide.incEdge (Ω.subdivide.portEquiv (.inl v) i) =
      match Ω.portEquiv v i with
      | .inl e => .inl e.1
      | .inr e => .inr e.1 := by
  dsimp [SignatureGrid.subdivide, SignatureGrid.incEdge]
  erw [Equiv.trans_apply]
  cases Ω.portEquiv v i <;> rfl

private lemma incEdge_subdivide_inr [Zero R] [One R] [DecidableEq D]
    (Ω : SignatureGrid R D V E) (e : E) (i : Fin 2) :
    Ω.subdivide.incEdge (Ω.subdivide.portEquiv (.inr e) i) =
      if i = 0 then .inl e else .inr e := by
  dsimp [SignatureGrid.subdivide, SignatureGrid.incEdge]
  fin_cases i <;> rfl

private lemma mapMatrix_subdivide_term_inl [Fintype D] [CommSemiring R] [DecidableEq D]
    (Ω : SignatureGrid R D V E) (T : Matrix D D R) (σ : E ⊕ E → D) (v : V) :
    (Ω.mapMatrix T).subdivide.toSignatureGrid.sig (.inl v)
      (fun i => σ ((Ω.mapMatrix T).subdivide.toSignatureGrid.incEdge
        ((Ω.mapMatrix T).subdivide.toSignatureGrid.portEquiv (.inl v) i))) =
    matAction T (Ω.sig v)
      (fun i => σ (Ω.subdivide.incEdge (Ω.subdivide.portEquiv (.inl v) i))) := by
  dsimp [SignatureGrid.subdivide, SignatureGrid.incEdge, SignatureGrid.mapMatrix]
  congr 1
  ext i
  erw [Equiv.trans_apply, Equiv.trans_apply]
  cases Ω.portEquiv v i <;> rfl

private lemma mapMatrix_subdivide_term_inr [Fintype D] [CommSemiring R] [DecidableEq D]
    (Ω : SignatureGrid R D V E) (T : Matrix D D R) (σ : E ⊕ E → D) (e : E) :
    (Ω.mapMatrix T).subdivide.toSignatureGrid.sig (.inr e)
      (fun i => σ ((Ω.mapMatrix T).subdivide.toSignatureGrid.incEdge
        ((Ω.mapMatrix T).subdivide.toSignatureGrid.portEquiv (.inr e) i))) =
    eqSignature D R
      (fun i => σ (Ω.subdivide.incEdge (Ω.subdivide.portEquiv (.inr e) i))) := by
  have h1 : (fun i : Fin ((Ω.mapMatrix T).subdivide.deg (.inr e)) =>
      σ ((Ω.mapMatrix T).subdivide.incEdge
        ((Ω.mapMatrix T).subdivide.portEquiv (.inr e) i))) =
      fun i : Fin 2 => σ (if i = 0 then .inl e else .inr e) := by
    ext i
    exact congrArg σ (incEdge_subdivide_inr (Ω.mapMatrix T) e i)
  have h2 : (fun i : Fin (Ω.subdivide.deg (.inr e)) =>
      σ (Ω.subdivide.incEdge (Ω.subdivide.portEquiv (.inr e) i))) =
      fun i : Fin 2 => σ (if i = 0 then .inl e else .inr e) := by
    ext i
    exact congrArg σ (incEdge_subdivide_inr Ω e i)
  erw [h1, h2]
  rfl

variable [CommSemiring R] [Fintype D] [Fintype V] [Fintype E] [DecidableEq E]

/-- **Subdivision preserves Holant** on any signature grid. -/
theorem SignatureGrid.holant_subdivide [DecidableEq D]
    (Ω : SignatureGrid R D V E) :
    Ω.subdivide.toSignatureGrid.holant = Ω.holant := by
  classical
  simp only [SignatureGrid.holant, TensorNetwork.contraction, SignatureGrid.toTensorNetwork]
  rw [← (Equiv.sumArrowEquivProdArrow E E D).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.prod_sum_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hdiag : ∀ b : E → D,
      (∏ x : E, Ω.subdivide.toSignatureGrid.sig (.inr x)
        (fun i => (Equiv.sumArrowEquivProdArrow E E D).symm (a, b)
          (Ω.subdivide.toSignatureGrid.incEdge
            (Ω.subdivide.toSignatureGrid.portEquiv (.inr x) i)))) =
      if a = b then (1 : R) else 0 := by
    intro b
    have hterm : ∀ x : E,
        Ω.subdivide.toSignatureGrid.sig (.inr x)
          (fun i => (Equiv.sumArrowEquivProdArrow E E D).symm (a, b)
            (Ω.subdivide.toSignatureGrid.incEdge
              (Ω.subdivide.toSignatureGrid.portEquiv (.inr x) i))) =
        eqSignature D R (fun i =>
          if i = 0 then (Equiv.sumArrowEquivProdArrow E E D).symm (a, b) (.inl x)
          else (Equiv.sumArrowEquivProdArrow E E D).symm (a, b) (.inr x)) := by
      intro x
      have harg : (fun i : Fin (Ω.subdivide.deg (.inr x)) =>
          (Equiv.sumArrowEquivProdArrow E E D).symm (a, b)
            (Ω.subdivide.incEdge (Ω.subdivide.portEquiv (.inr x) i))) =
          fun i : Fin 2 =>
            if i = 0 then (Equiv.sumArrowEquivProdArrow E E D).symm (a, b) (.inl x)
            else (Equiv.sumArrowEquivProdArrow E E D).symm (a, b) (.inr x) := by
        ext i
        rw [incEdge_subdivide_inr Ω x i]
        split_ifs <;> rfl
      change Ω.subdivide.sig (.inr x) _ = _
      rw [harg]
      rfl
    simp_rw [hterm]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun e _ => ?_
      simp [eqSignature]
    · simp only [hab, ↓reduceIte]
      obtain ⟨e, he⟩ := Function.ne_iff.mp hab
      refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
      simp [eqSignature, he]
  simp_rw [hdiag]
  rw [Finset.sum_eq_single a]
  · simp only [ite_true, mul_one]
    refine Fintype.prod_congr _ _ fun v => ?_
    have harg : (fun i : Fin (Ω.subdivide.deg (.inl v)) =>
        (Equiv.sumArrowEquivProdArrow E E D).symm (a, a)
          (Ω.subdivide.incEdge (Ω.subdivide.portEquiv (.inl v) i))) =
        fun i : Fin (Ω.deg v) => a (Ω.incEdge (Ω.portEquiv v i)) := by
      ext i
      rw [incEdge_subdivide_inl Ω v i]
      cases Ω.portEquiv v i <;> simp [SignatureGrid.incEdge]
    change Ω.sig v _ = _
    rw [harg]
  · intro b _ hb
    simp [Ne.symm hb]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- **Orthogonal Holographic Invariance**: For any matrix `T` satisfying `Tᵀ * T = 1` and
`T * Tᵀ = 1`, applying `T^{⊗ deg v}` at every vertex preserves `Holant`. -/
theorem orthogonal_holant_invariant [DecidableEq D]
    (Ω : SignatureGrid R D V E) (T : Matrix D D R)
    (hT1 : Tᵀ * T = 1) (hT2 : T * Tᵀ = 1) :
    (Ω.mapMatrix T).holant = Ω.holant := by
  rw [← (Ω.mapMatrix T).holant_subdivide, ← Ω.holant_subdivide]
  have htrans := valiant_holant_theorem Ω.subdivide Tᵀ T hT1
  rw [← htrans]
  simp only [SignatureGrid.holant, TensorNetwork.contraction, SignatureGrid.toTensorNetwork]
  refine Finset.sum_congr rfl fun σ _ => Fintype.prod_congr _ _ fun w => ?_
  rw [holant_holographicTransform_term]
  cases w with
  | inl v =>
    rw [mapMatrix_subdivide_term_inl]
    change matAction T (Ω.sig v) _ =
      (if true = true then rowMatAction (Ω.sig v) Tᵀ else matAction T (Ω.sig v)) _
    simp only [↓reduceIte]
    rw [← matAction_transpose_eq_rowMatAction, Matrix.transpose_transpose]
    rfl
  | inr e =>
    rw [mapMatrix_subdivide_term_inr]
    change eqSignature D R _ =
      (if false = true then rowMatAction (eqSignature D R) Tᵀ else matAction T (eqSignature D R)) _
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [matAction_eqSignature_of_mul_transpose_eq_one hT2]
    rfl

end SubdivideAndOrthogonal

end Cslib.Circuits.Frontier
