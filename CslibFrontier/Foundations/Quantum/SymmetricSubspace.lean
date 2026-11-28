module

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Data.Sym.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Sym.NatCard
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.GroupTheory.GroupAction.Quotient
import CslibFrontier.Computability.Circuit.Quantum.Oracle.BBBV

/-!
# Symmetric Subspaces and Reflection Approximation

This module formalizes the symmetric subspace `Sym^ℓ (ℂ^α)` of `ℓ`-fold tensor powers, its
orthogonal projection and dimension formula, and multi-copy reflection approximation bounds.

## Main definitions

* `CslibFrontier.Quantum.SymmetricSubspace.symProj`: orthogonal projector onto `Sym^ℓ (ℂ^α)`.
* `CslibFrontier.Quantum.SymmetricSubspace.tensorPower`: `ℓ`-fold tensor power `|ψ⟩^{⊗ ℓ}`.
* `CslibFrontier.Quantum.SymmetricSubspace.vecReflection`,
  `CslibFrontier.Quantum.SymmetricSubspace.symReflection`: single-state and symmetric-subspace
  reflections.
* `CslibFrontier.Quantum.SymmetricSubspace.VarCopies`,
  `CslibFrontier.Quantum.SymmetricSubspace.varSymReflection`: variable-copy symmetric-subspace
  reflection register and unitary.

## Main results

* `CslibFrontier.Quantum.SymmetricSubspace.trace_symProj`: Burnside trace formula
  `Tr(Π_{Sym^ℓ}) = (D + ℓ - 1).choose ℓ`.
* `CslibFrontier.Quantum.SymmetricSubspace.posSemidef_symProj_sub_pureState_tensorPower`:
  Loewner bound `(|ψ⟩⟨ψ|)^{⊗ ℓ} ≤ Π_{Sym^ℓ}`.
* `CslibFrontier.Quantum.SymmetricSubspace.symReflection_traceDistance_le`: `Q`-query trace
  distance bound `2 * Q / √(ℓ + 1)` between single-state reflection and symmetric-subspace
  reflection given `ℓ` copies.
* `CslibFrontier.Quantum.SymmetricSubspace.varSymReflection_traceDistance_le`: variable-copy
  refinement `2 * Q / √(ℓ - T + 1)` when at least `ℓ - T` copies remain before each query.
-/

public section

namespace CslibFrontier.Quantum.SymmetricSubspace

open Cslib.Quantum CslibFrontier.Quantum.BBBV Matrix Finset
open scoped ComplexOrder Kronecker

/-! ### Symmetric subspace projection and tensor powers -/

/-- The projection matrix onto the symmetric subspace `Sym^ℓ (ℂ^α)` of `(Fin ℓ → α)`. -/
@[expose] noncomputable def symProj (α : Type*) [DecidableEq α] (ℓ : ℕ) :
    Matrix (Fin ℓ → α) (Fin ℓ → α) ℂ :=
  Matrix.of fun u v =>
    ((Nat.factorial ℓ : ℝ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin ℓ), if u = v ∘ σ then 1 else 0

/-- Entry formula for `symProj`. -/
theorem symProj_apply (α : Type*) [DecidableEq α] (ℓ : ℕ) (u v : Fin ℓ → α) :
    symProj α ℓ u v =
      ((Nat.factorial ℓ : ℝ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin ℓ), if u = v ∘ σ then 1 else 0 :=
  rfl

/-- `symProj` is Hermitian. -/
theorem symProj_conjTranspose (α : Type*) [DecidableEq α] (ℓ : ℕ) :
    (symProj α ℓ)ᴴ = symProj α ℓ := by
  ext u v
  simp only [symProj, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
    Complex.star_def, Complex.conj_ofReal, map_inv₀, map_sum, apply_ite (starRingEnd ℂ),
    map_one, map_zero]
  congr 1
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin ℓ)))
    (fun σ : Equiv.Perm (Fin ℓ) => if v = u ∘ ⇑σ then (1 : ℂ) else 0)).symm.trans ?_
  refine sum_congr rfl fun σ _ => ?_
  have heq : (v = u ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin ℓ))) ↔ (u = v ∘ ⇑σ) := by
    constructor
    · rintro rfl; ext i; simp [Function.comp_apply]
    · rintro rfl; ext i; simp [Function.comp_apply]
  simp only [Equiv.inv_apply, heq]

/-- `symProj` is idempotent: `symProj * symProj = symProj`. -/
theorem symProj_mul_self (α : Type*) [Fintype α] [DecidableEq α] (ℓ : ℕ) :
    symProj α ℓ * symProj α ℓ = symProj α ℓ := by
  have hfac : ((Nat.factorial ℓ : ℝ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  ext u v
  simp only [Matrix.mul_apply, symProj, Matrix.of_apply]
  have hinner : ∀ w : Fin ℓ → α,
      (((Nat.factorial ℓ : ℝ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin ℓ), if u = w ∘ σ then 1 else 0) *
      (((Nat.factorial ℓ : ℝ) : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin ℓ), if w = v ∘ τ then 1 else 0) =
      ((Nat.factorial ℓ : ℝ) : ℂ)⁻¹ * ((Nat.factorial ℓ : ℝ) : ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin ℓ), ∑ τ : Equiv.Perm (Fin ℓ),
 if u = w ∘ σ ∧ w = v ∘ τ then (1: ℂ) else 0:= fun w => by
    rw [mul_mul_mul_comm, Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    split_ifs <;> simp_all
  simp_rw [hinner, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ σ : Equiv.Perm (Fin ℓ), ∑ w : Fin ℓ → α, ∑ τ : Equiv.Perm (Fin ℓ),
 if u = w ∘ σ ∧ w = v ∘ τ then (1: ℂ) else 0) =
      ((Nat.factorial ℓ : ℝ) : ℂ) * ∑ ρ : Equiv.Perm (Fin ℓ), if u = v ∘ ρ then 1 else 0 := by
    have hstep : ∀ σ : Equiv.Perm (Fin ℓ),
        (∑ w : Fin ℓ → α, ∑ τ : Equiv.Perm (Fin ℓ),
 if u = w ∘ σ ∧ w = v ∘ τ then (1: ℂ) else 0) =
        ∑ ρ : Equiv.Perm (Fin ℓ), if u = v ∘ ρ then 1 else 0 := fun σ => by
      rw [Finset.sum_comm]
      have h1 : ∀ τ : Equiv.Perm (Fin ℓ),
          (∑ w : Fin ℓ → α, if u = w ∘ σ ∧ w = v ∘ τ then (1 : ℂ) else 0) =
          if u = (v ∘ τ) ∘ σ then 1 else 0 := fun τ => by
        rw [sum_eq_single (v ∘ τ)]
        · simp
        · intro w _ hw; simp [hw]
        · intro h; exact absurd (mem_univ _) h
      simp_rw [h1]
      exact Equiv.sum_comp (Equiv.mulRight σ)
        (fun ρ : Equiv.Perm (Fin ℓ) => if u = v ∘ ⇑ρ then (1 : ℂ) else 0)
    simp_rw [hstep, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    simp
  rw [hswap]
  field_simp [hfac]

/-- `symProj` is positive semidefinite. -/
theorem posSemidef_symProj (α : Type*) [Finite α] [DecidableEq α] (ℓ : ℕ) :
    (symProj α ℓ).PosSemidef := by
  have := Fintype.ofFinite α
  have h := Matrix.posSemidef_conjTranspose_mul_self (symProj α ℓ)
  rwa [symProj_conjTranspose, symProj_mul_self] at h

/-- Permutation invariance of `symProj` on the left. -/
theorem symProj_apply_comp_left {α : Type*} [DecidableEq α] {ℓ : ℕ}
    (τ : Equiv.Perm (Fin ℓ)) (u v : Fin ℓ → α) :
    symProj α ℓ (u ∘ τ) v = symProj α ℓ u v := by
  simp only [symProj, Matrix.of_apply]
  congr 1
  refine (Equiv.sum_comp (Equiv.mulRight τ)
    (fun σ : Equiv.Perm (Fin ℓ) => if u ∘ ⇑τ = v ∘ ⇑σ then (1 : ℂ) else 0)).symm.trans ?_
  refine sum_congr rfl fun σ _ => ?_
  have heq : (u ∘ ⇑τ = v ∘ ⇑(σ * τ)) ↔ (u = v ∘ ⇑σ) := by
    constructor
    · intro h; ext i
      have := congrFun h (τ⁻¹ i)
      simpa [Function.comp_apply] using this
    · rintro rfl; ext i; simp [Function.comp_apply]
  simp only [Equiv.coe_mulRight, heq]

/-- Helper: two tuples in `Fin ℓ → α` have the same multiset iff they differ by a permutation. -/
private theorem multiset_ofFn_eq_iff_exists_perm {α : Type*} :
    ∀ {ℓ : ℕ} (u v : Fin ℓ → α),
      Multiset.ofList (List.ofFn u) = Multiset.ofList (List.ofFn v) ↔
        ∃ σ : Equiv.Perm (Fin ℓ), u ∘ ⇑σ = v
  | 0, u, v => by
    constructor
    · intro _; exact ⟨1, funext fun i => Fin.elim0 i⟩
    · intro _; simp
  | ℓ + 1, u, v => by
    classical
    constructor
    · intro h
      have hmem : v 0 ∈ Multiset.ofList (List.ofFn u) := by
        rw [h]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨0, rfl⟩)
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hmem)
      let τ : Equiv.Perm (Fin (ℓ + 1)) := Equiv.swap 0 j
      let u' : Fin (ℓ + 1) → α := u ∘ ⇑τ
      have hu'0 : u' 0 = v 0 := by simp [u', τ, hj]
      have hms_u' : Multiset.ofList (List.ofFn u') = Multiset.ofList (List.ofFn u) := by
        exact Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm τ u)
      have hms_eq : Multiset.ofList (List.ofFn u') = Multiset.ofList (List.ofFn v) :=
        hms_u'.trans h
      have htail : Multiset.ofList (List.ofFn fun k : Fin ℓ => u' k.succ) =
          Multiset.ofList (List.ofFn fun k : Fin ℓ => v k.succ) := by
        rw [List.ofFn_succ, List.ofFn_succ, hu'0] at hms_eq
        exact Multiset.cons_inj_right _ |>.mp hms_eq
      obtain ⟨σ', hσ'⟩ := (multiset_ofFn_eq_iff_exists_perm _ _).mp htail
      let eσ : Equiv.Perm (Fin (ℓ + 1)) :=
        { toFun := Fin.cases 0 (fun k => (σ' k).succ)
          invFun := Fin.cases 0 (fun k => (σ'.symm k).succ)
          left_inv := fun i => Fin.cases (by simp) (fun k => by simp) i
          right_inv := fun i => Fin.cases (by simp) (fun k => by simp) i }
      refine ⟨τ * eσ, ?_⟩
      ext i
      refine Fin.cases ?_ (fun k => ?_) i
      · change u (τ (eσ 0)) = v 0
        have he0 : eσ 0 = 0 := rfl
        rw [he0]; exact hu'0
      · have hk := congrFun hσ' k
        simpa [eσ, u', Function.comp_apply] using hk
    · rintro ⟨σ, rfl⟩
      exact Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm σ u).symm

/-- Trace of `symProj α ℓ` equals `((D + ℓ - 1).choose ℓ)` when `α` is nonempty or `ℓ = 0`. -/
theorem trace_symProj (α : Type*) [Fintype α] [DecidableEq α] (ℓ : ℕ)
    (_h : Nonempty α ∨ ℓ = 0) :
    (symProj α ℓ).trace = (((Fintype.card α + ℓ - 1).choose ℓ : ℝ) : ℂ) := by
  classical
 -- Use Burnside's lemma via the quotient by `Equiv.Perm (Fin ℓ)`, which is in bijection
 -- with `Sym α ℓ`.
  let _instAct : MulAction (Equiv.Perm (Fin ℓ)) (Fin ℓ → α) :=
    { smul := fun σ u => u ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin ℓ))
      one_smul := fun u => rfl
      mul_smul := fun σ τ u => by
        ext i
        change u (τ⁻¹ (σ⁻¹ i)) = u ((σ * τ)⁻¹ i)
        rw [_root_.mul_inv_rev, Equiv.Perm.mul_apply] }
  have htr : (symProj α ℓ).trace =
      ((Nat.factorial ℓ : ℝ) : ℂ)⁻¹ *
        ((∑ σ : Equiv.Perm (Fin ℓ), (MulAction.fixedBy (Fin ℓ → α) σ).ncard : ℕ) : ℂ) := by
    rw [Matrix.trace, Finset.sum_congr rfl fun u _ => rfl]
    simp only [Matrix.diag, symProj, Matrix.of_apply, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    push_cast
    refine sum_congr rfl fun σ _ => ?_
    have hcard : (MulAction.fixedBy (Fin ℓ → α) σ).ncard =
        #{u : Fin ℓ → α | u = u ∘ σ} := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext u
      simp only [Set.mem_toFinset, MulAction.mem_fixedBy, mem_filter, mem_univ, true_and]
      constructor
      · intro hu; ext i
        have := congrFun hu (σ i)
        simpa [HSMul.hSMul, SMul.smul, Function.comp_apply] using this
      · intro hu; ext i
        have := congrFun hu (σ⁻¹ i)
        simpa [HSMul.hSMul, SMul.smul, Function.comp_apply] using this
    rw [hcard, Finset.card_eq_sum_ones, Nat.cast_sum]
    rw [Finset.sum_filter]
    simp
  let toSym : (Fin ℓ → α) → Sym α ℓ := fun u => ⟨Multiset.ofList (List.ofFn u), by simp⟩
  have htoSym : ∀ u v : Fin ℓ → α,
      toSym u = toSym v ↔ ∃ σ : Equiv.Perm (Fin ℓ), σ • v = u := by
    intro u v
    constructor
    · intro h
      have hms := congrArg Subtype.val h
      obtain ⟨σ, hσ⟩ := (multiset_ofFn_eq_iff_exists_perm v u).mp hms.symm
      refine ⟨σ⁻¹, ?_⟩
      change v ∘ ⇑((σ⁻¹)⁻¹ : Equiv.Perm (Fin ℓ)) = u
      simpa using hσ
    · rintro ⟨σ, rfl⟩
      apply Subtype.ext
      change Multiset.ofList (List.ofFn (v ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin ℓ)))) =
        Multiset.ofList (List.ofFn v)
      exact Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm σ⁻¹ v)
  have hbij : Fintype.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin ℓ)) (Fin ℓ → α)) =
      Fintype.card (Sym α ℓ) := by
    refine Fintype.card_congr (Equiv.ofBijective
      (Quotient.lift toSym fun u v h => (htoSym u v).mpr h) ⟨?_, ?_⟩)
    · intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with
      | h u =>
        induction q₂ using Quotient.inductionOn with
        | h v =>
          exact Quotient.sound ((htoSym u v).mp hq)
    · intro s
      obtain ⟨l, hl⟩ := Quotient.exists_rep s.1
      have hlen : l.length = ℓ := by
        have hcoe : (l : Multiset α) = s.1 := hl
        have := s.2
        rw [← hcoe, Multiset.coe_card] at this
        exact this
      let u : Fin ℓ → α := fun i => l[i.val]'(by omega)
      refine ⟨Quotient.mk _ u, ?_⟩
      apply Subtype.ext
      change Multiset.ofList (List.ofFn u) = s.1
      rw [← hl]
      congr 1
      refine List.ext_getElem (by simp [u, hlen]) fun i hi _ => ?_
      simp [u]
  have hburn_nat :
      (∑ σ : Equiv.Perm (Fin ℓ), (MulAction.fixedBy (Fin ℓ → α) σ).ncard) =
        Fintype.card (Sym α ℓ) * Nat.factorial ℓ := by
    have h1 : ∀ σ : Equiv.Perm (Fin ℓ),
        (MulAction.fixedBy (Fin ℓ → α) σ).ncard =
          Fintype.card (MulAction.fixedBy (Fin ℓ → α) σ) := fun σ =>
      Set.ncard_eq_toFinset_card' _ |>.trans (by simp [Set.toFinset_card])
    simp_rw [h1]
    have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (Equiv.Perm (Fin ℓ)) (Fin ℓ → α)
    rw [hb, hbij, Fintype.card_perm, Fintype.card_fin]
  have hsym_card : Fintype.card (Sym α ℓ) = (Fintype.card α + ℓ - 1).choose ℓ := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := α)]
    exact Sym.natCard_sym_eq_choose α ℓ
  rw [htr, hburn_nat, hsym_card]
  have hfac : ((Nat.factorial ℓ : ℝ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  push_cast
  field_simp [hfac]

/-- The `ℓ`-th tensor power `|ψ⟩^{⊗ ℓ}` in `EuclideanSpace ℂ (Fin ℓ → α)`. -/
@[expose] noncomputable def tensorPower {α : Type*} (ψ : EuclideanSpace ℂ α) (ℓ : ℕ) :
    EuclideanSpace ℂ (Fin ℓ → α) :=
  WithLp.toLp 2 fun u => ∏ i : Fin ℓ, ψ.ofLp (u i)

/-- Coordinate formula for `tensorPower`. -/
theorem tensorPower_ofLp {α : Type*} (ψ : EuclideanSpace ℂ α) (ℓ : ℕ) (u : Fin ℓ → α) :
    (tensorPower ψ ℓ).ofLp u = ∏ i : Fin ℓ, ψ.ofLp (u i) :=
  rfl

/-- The norm of `tensorPower ψ ℓ` is `‖ψ‖ ^ ℓ`. -/
theorem norm_tensorPower {α : Type*} [Fintype α] (ψ : EuclideanSpace ℂ α) (ℓ : ℕ) :
    ‖tensorPower ψ ℓ‖ = ‖ψ‖ ^ ℓ := by
  have hsq : ‖tensorPower ψ ℓ‖ ^ 2 = (‖ψ‖ ^ ℓ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← pow_mul, mul_comm ℓ 2, pow_mul, EuclideanSpace.norm_sq_eq]
    simp only [tensorPower, PiLp.toLp_apply, norm_prod, ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun (_ : Fin ℓ) (a : α) => ‖ψ.ofLp a‖ ^ 2), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have h1 : 0 ≤ ‖tensorPower ψ ℓ‖ := norm_nonneg _
  have h2 : 0 ≤ ‖ψ‖ ^ ℓ := pow_nonneg (norm_nonneg _) ℓ
  nlinarith

/-- `symProj` fixes every tensor power `|ψ⟩^{⊗ ℓ}`. -/
theorem symProj_mulVec_tensorPower {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : EuclideanSpace ℂ α) (ℓ : ℕ) :
    symProj α ℓ *ᵥ (tensorPower ψ ℓ).ofLp = (tensorPower ψ ℓ).ofLp := by
  have hfac : ((Nat.factorial ℓ : ℝ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  ext u
  simp only [mulVec, dotProduct, symProj, Matrix.of_apply, tensorPower, PiLp.toLp_apply]
  have hstep : ∀ v : Fin ℓ → α,
      (((Nat.factorial ℓ : ℝ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin ℓ), if u = v ∘ σ then 1 else 0) *
        (∏ i : Fin ℓ, ψ.ofLp (v i)) =
      ((Nat.factorial ℓ : ℝ) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin ℓ),
 if u = v ∘ σ then ∏ i: Fin ℓ, ψ.ofLp (v i) else 0:= fun v => by
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun σ _ => by split_ifs <;> simp
  simp_rw [hstep, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ σ : Equiv.Perm (Fin ℓ),
      (∑ v : Fin ℓ → α, if u = v ∘ σ then ∏ i : Fin ℓ, ψ.ofLp (v i) else 0) =
      ∏ i : Fin ℓ, ψ.ofLp (u i) := fun σ => by
    rw [sum_eq_single (u ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin ℓ)))]
    · have hcomp : u = (u ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin ℓ))) ∘ ⇑σ := by
        ext i; simp [Function.comp_apply]
      have hite : (if u = (u ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin ℓ))) ∘ ⇑σ then
          ∏ i : Fin ℓ, ψ.ofLp ((u ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin ℓ))) i) else 0) =
          ∏ i : Fin ℓ, ψ.ofLp ((u ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin ℓ))) i) := by
        split_ifs
        rfl
      rw [hite]
      exact Equiv.prod_comp σ⁻¹ (fun i => ψ.ofLp (u i))
    · intro v _ hv
      have hne : u ≠ v ∘ ⇑σ := fun h => hv (by ext i; rw [h]; simp [Function.comp_apply])
      simp [hne]
    · intro h; exact absurd (mem_univ _) h
  simp_rw [hinner, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hcast : ((Nat.factorial ℓ : ℕ) : ℂ) = ((Nat.factorial ℓ : ℝ) : ℂ) := by norm_cast
  rw [hcast]
  field_simp [hfac]

/-- For a unit vector `ψ`, `pureState (tensorPower ψ ℓ) ≤ symProj α ℓ` in the Loewner order. -/
theorem posSemidef_symProj_sub_pureState_tensorPower {α : Type*} [Fintype α] [DecidableEq α]
    {ψ : EuclideanSpace ℂ α} (hψ : ‖ψ‖ = 1) (ℓ : ℕ) :
    (symProj α ℓ - pureState (tensorPower ψ ℓ)).PosSemidef := by
  have hP := symProj_conjTranspose α ℓ
  have hP2 := symProj_mul_self α ℓ
  have hPv : symProj α ℓ * pureState (tensorPower ψ ℓ) = pureState (tensorPower ψ ℓ) := by
    ext u v
    simp only [Matrix.mul_apply, pureState_apply]
    have hmul := congrFun (symProj_mulVec_tensorPower ψ ℓ) u
    simp only [mulVec, dotProduct] at hmul
    calc ∑ w : Fin ℓ → α, symProj α ℓ u w * ((tensorPower ψ ℓ).ofLp w *
            star ((tensorPower ψ ℓ).ofLp v))
        = (∑ w : Fin ℓ → α, symProj α ℓ u w * (tensorPower ψ ℓ).ofLp w) *
            star ((tensorPower ψ ℓ).ofLp v) := by
          rw [Finset.sum_mul]; refine sum_congr rfl fun _ _ => by ring
      _ = (tensorPower ψ ℓ).ofLp u * star ((tensorPower ψ ℓ).ofLp v) := by rw [hmul]
  have hvP : pureState (tensorPower ψ ℓ) * symProj α ℓ = pureState (tensorPower ψ ℓ) := by
    have := congrArg Matrix.conjTranspose hPv
    rwa [conjTranspose_mul, hP, (posSemidef_pureState _).isHermitian.eq] at this
  have hv2 : pureState (tensorPower ψ ℓ) * pureState (tensorPower ψ ℓ) =
      pureState (tensorPower ψ ℓ) := by
    ext u v
    simp only [Matrix.mul_apply, pureState_apply]
    have hnorm : (∑ w : Fin ℓ → α, star ((tensorPower ψ ℓ).ofLp w) *
        (tensorPower ψ ℓ).ofLp w) = 1 := by
      have h := EuclideanSpace.norm_sq_eq (tensorPower ψ ℓ)
      rw [norm_tensorPower, hψ, one_pow, one_pow] at h
      have hc : ((∑ w : Fin ℓ → α, ‖(tensorPower ψ ℓ).ofLp w‖ ^ 2 : ℝ) : ℂ) = 1 := by
        exact_mod_cast h.symm
      rw [Complex.ofReal_sum] at hc
      convert hc using 1
      refine sum_congr rfl fun w _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    calc ∑ w : Fin ℓ → α, (tensorPower ψ ℓ).ofLp u * star ((tensorPower ψ ℓ).ofLp w) *
            ((tensorPower ψ ℓ).ofLp w * star ((tensorPower ψ ℓ).ofLp v))
        = (tensorPower ψ ℓ).ofLp u * (∑ w : Fin ℓ → α, star ((tensorPower ψ ℓ).ofLp w) *
            (tensorPower ψ ℓ).ofLp w) * star ((tensorPower ψ ℓ).ofLp v) := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine sum_congr rfl fun _ _ => by ring
      _ = (tensorPower ψ ℓ).ofLp u * star ((tensorPower ψ ℓ).ofLp v) := by rw [hnorm, mul_one]
  have hidemp : (symProj α ℓ - pureState (tensorPower ψ ℓ))ᴴ *
      (symProj α ℓ - pureState (tensorPower ψ ℓ)) =
      symProj α ℓ - pureState (tensorPower ψ ℓ) := by
    rw [conjTranspose_sub, hP, (posSemidef_pureState _).isHermitian.eq,
      sub_mul, mul_sub, mul_sub, hP2, hPv, hvP, hv2]
    abel
  rw [← hidemp]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-! ### Ji–Liu–Song reflection simulation -/

/-- Canonical equivalence `α × (Fin ℓ → α) ≃ (Fin (ℓ + 1) → α)` via `Fin.cons`. -/
def consEquiv (α : Type*) (ℓ : ℕ) : α × (Fin ℓ → α) ≃ (Fin (ℓ + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, fun i => w i.succ)
  left_inv p := by ext <;> simp
  right_inv w := by
    ext i
    exact Fin.cases (by simp) (fun j => by simp) i

/-- The symmetric projection on `α × (Fin ℓ → α)` induced by `symProj α (ℓ + 1)`. -/
noncomputable def symProjHead (α : Type*) [DecidableEq α] (ℓ : ℕ) :
    Matrix (α × (Fin ℓ → α)) (α × (Fin ℓ → α)) ℂ :=
  (symProj α (ℓ + 1)).submatrix (consEquiv α ℓ) (consEquiv α ℓ)

/-- **Core symmetric-subspace identity**: for unit `ψ` and orthogonal `v` (`⟪ψ, v⟫ = 0`),
`‖symProjHead α ℓ (v ⊗ ψ^{⊗ ℓ})‖² = (ℓ + 1)⁻¹ * ‖v‖²`. -/
theorem norm_symProjHead_perp_sq {α : Type*} [Fintype α] [DecidableEq α]
    {ψ v : EuclideanSpace ℂ α} (hψ : ‖ψ‖ = 1) (horth : inner ℂ ψ v = 0) (ℓ : ℕ) :
    ‖WithLp.toLp 2 (symProjHead α ℓ *ᵥ (prodState v (tensorPower ψ ℓ)).ofLp)‖ ^ 2 =
      ((ℓ + 1 : ℝ)⁻¹) * ‖v‖ ^ 2 := by
 -- Step 1: Simplify `(symProjHead *ᵥ (v ⊗ ψ^{⊗ ℓ}))` on `w = cons u₀ u`.
  have hformula : ∀ (w : Fin (ℓ + 1) → α),
      (symProjHead α ℓ *ᵥ (prodState v (tensorPower ψ ℓ)).ofLp) ((consEquiv α ℓ).symm w) =
        ((ℓ + 1 : ℝ) : ℂ)⁻¹ *
          ∑ k : Fin (ℓ + 1), v.ofLp (w k) * ∏ j ∈ univ.erase k, ψ.ofLp (w j) := by
    intro w
    let p := (consEquiv α ℓ).symm w
    have hp : consEquiv α ℓ p = w := (consEquiv α ℓ).apply_symm_apply w
    simp only [mulVec, dotProduct, symProjHead, submatrix_apply, symProj, Matrix.of_apply,
      prodState_apply, tensorPower]
    rw [hp]
    have hcons :
        (∑ i : α × (Fin ℓ → α),
          (((Nat.factorial (ℓ + 1) : ℝ) : ℂ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin (ℓ + 1)), if w = consEquiv α ℓ i ∘ ⇑σ then 1 else 0) *
            (v.ofLp i.1 * ∏ j : Fin ℓ, ψ.ofLp (i.2 j))) =
        ∑ z : Fin (ℓ + 1) → α,
          (((Nat.factorial (ℓ + 1) : ℝ) : ℂ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin (ℓ + 1)), if w = z ∘ ⇑σ then 1 else 0) *
            (v.ofLp (z 0) * ∏ j : Fin ℓ, ψ.ofLp (z j.succ)) := by
      refine (sum_congr rfl fun i _ => ?_).trans ((consEquiv α ℓ).sum_comp _)
      simp [consEquiv]
    rw [hcons]
    have hterm : ∀ z : Fin (ℓ + 1) → α,
        (((Nat.factorial (ℓ + 1) : ℝ) : ℂ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin (ℓ + 1)), if w = z ∘ σ then 1 else 0) *
          (v.ofLp (z 0) * ∏ i : Fin ℓ, ψ.ofLp (z i.succ)) =
        ((Nat.factorial (ℓ + 1) : ℝ) : ℂ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin (ℓ + 1)),
 if w = z ∘ σ then (v.ofLp (z 0) * ∏ i: Fin ℓ, ψ.ofLp (z i.succ)) else 0:= by
      intro z
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine sum_congr rfl fun σ _ => by split_ifs <;> simp
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hper_sigma : ∀ σ : Equiv.Perm (Fin (ℓ + 1)),
        (∑ z : Fin (ℓ + 1) → α,
 if w = z ∘ σ then (v.ofLp (z 0) * ∏ i: Fin ℓ, ψ.ofLp (z i.succ)) else 0) =
        v.ofLp (w (σ⁻¹ 0)) * ∏ j ∈ univ.erase (σ⁻¹ 0), ψ.ofLp (w j) := fun σ => by
      rw [sum_eq_single (w ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin (ℓ + 1))))]
      · have hcomp : w = (w ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin (ℓ + 1)))) ∘ ⇑σ := by
          ext i; simp [Function.comp_apply]
        have hite : (if w = (w ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin (ℓ + 1)))) ∘ ⇑σ then
            v.ofLp ((w ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin (ℓ + 1)))) 0) *
              ∏ i : Fin ℓ, ψ.ofLp ((w ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin (ℓ + 1)))) i.succ) else 0) =
            v.ofLp ((w ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin (ℓ + 1)))) 0) *
              ∏ i : Fin ℓ, ψ.ofLp ((w ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin (ℓ + 1)))) i.succ) := by
          split_ifs
          rfl
        rw [hite]
        congr 1
 -- Reindex `∏ i: Fin ℓ, ψ ((w ∘ σ⁻¹) i.succ) = ∏ j ≠ σ⁻¹ 0, ψ (w j)`.
        have hbi : Finset.image (fun i : Fin ℓ => σ⁻¹ i.succ) univ = univ.erase (σ⁻¹ 0) := by
          ext j
          simp only [mem_image, mem_univ, true_and, mem_erase]
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨σ⁻¹.injective.ne (Fin.succ_ne_zero i), trivial⟩
          · intro hj
            obtain ⟨m, hm⟩ := Fin.exists_succ_eq.mpr (show σ j ≠ 0 from fun h0 =>
              hj.1 (by rw [← h0]; simp))
            exact ⟨m, by rw [hm]; simp⟩
        rw [← hbi, Finset.prod_image (fun i _ j _ h => Fin.succ_injective _ (σ⁻¹.injective h))]
        rfl
      · intro z _ hz
        have hne : w ≠ z ∘ σ := fun h => hz (by ext i; rw [h]; simp [Function.comp_apply])
        simp [hne]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hper_sigma]
 -- Group `σ` by `k = σ⁻¹ 0`! Each fiber has `ℓ!` elements.
    have hfiber : ∀ k : Fin (ℓ + 1),
        (#(univ.filter fun σ : Equiv.Perm (Fin (ℓ + 1)) => σ⁻¹ 0 = k) : ℂ) =
          ((Nat.factorial ℓ : ℝ) : ℂ) := fun k => by
 -- Bijection between `{σ | σ⁻¹ 0 = k}` and `Equiv.Perm (Fin ℓ)` via `Equiv.Perm.decomposeFin`.
      have hcard : #(univ.filter fun σ : Equiv.Perm (Fin (ℓ + 1)) => σ⁻¹ 0 = k) =
          Nat.factorial ℓ := by
        have heq_f : #(univ.filter fun σ : Equiv.Perm (Fin (ℓ + 1)) => σ⁻¹ 0 = k) =
            #(univ.filter fun σ : Equiv.Perm (Fin (ℓ + 1)) => σ 0 = k) := by
          refine Finset.card_bij (fun σ _ => σ⁻¹) (fun σ hσ => by simpa using hσ)
            (fun _ _ _ _ h => inv_injective h)
            (fun σ hσ => ⟨σ⁻¹, by
              simp only [mem_filter, mem_univ, true_and, inv_inv]
              exact (mem_filter.mp hσ).2, inv_inv σ⟩)
        rw [heq_f]
        have hbij : #(univ.filter fun σ : Equiv.Perm (Fin (ℓ + 1)) => σ 0 = k) =
            Fintype.card (Equiv.Perm (Fin ℓ)) := by
          refine Finset.card_bij
            (fun σ hσ => (Equiv.Perm.decomposeFin.toFun σ).2)
            (fun _ _ => mem_univ _) ?_ ?_
          · intro σ₁ hσ₁ σ₂ hσ₂ h2
            have h1₁ : (Equiv.Perm.decomposeFin σ₁).1 = k := by
              simpa [Equiv.Perm.decomposeFin] using (mem_filter.mp hσ₁).2
            have h1₂ : (Equiv.Perm.decomposeFin σ₂).1 = k := by
              simpa [Equiv.Perm.decomposeFin] using (mem_filter.mp hσ₂).2
            exact Equiv.Perm.decomposeFin.injective (Prod.ext (h1₁.trans h1₂.symm) h2)
          · intro τ _
            refine ⟨Equiv.Perm.decomposeFin.symm (k, τ), ?_, by simp⟩
            simp [Equiv.Perm.decomposeFin]
        rw [hbij, Fintype.card_perm, Fintype.card_fin]
      rw [hcard]; norm_cast
    have hgroup :
        (∑ σ : Equiv.Perm (Fin (ℓ + 1)),
          v.ofLp (w (σ⁻¹ 0)) * ∏ j ∈ univ.erase (σ⁻¹ 0), ψ.ofLp (w j)) =
        ((Nat.factorial ℓ : ℝ) : ℂ) *
          ∑ k : Fin (ℓ + 1), v.ofLp (w k) * ∏ j ∈ univ.erase k, ψ.ofLp (w j) := by
      rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to
        (g := fun σ : Equiv.Perm (Fin (ℓ + 1)) => σ⁻¹ 0) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2], sum_const, nsmul_eq_mul,
        hfiber k]
    rw [hgroup, ← mul_assoc, Nat.factorial_succ]
    push_cast
    have hfac : ((Nat.factorial ℓ : ℝ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
    have h1 : ((ℓ : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero ℓ)
    field_simp [hfac, h1]
 -- Step 2: Compute squared L² norm via orthogonality of the `ℓ + 1` branches `χ_k`.
  let χ : Fin (ℓ + 1) → EuclideanSpace ℂ (Fin (ℓ + 1) → α) := fun k =>
    WithLp.toLp 2 fun w => v.ofLp (w k) * ∏ j ∈ univ.erase k, ψ.ofLp (w j)
  have hinner_χ : ∀ k₁ k₂ : Fin (ℓ + 1),
      inner ℂ (χ k₁) (χ k₂) = if k₁ = k₂ then ((‖v‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro k₁ k₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [↓reduceIte, χ, Pi.star_apply, star_mul', star_prod]
      have hrewrite : ∀ w : Fin (ℓ + 1) → α,
          (v.ofLp (w k₁) * ∏ j ∈ univ.erase k₁, ψ.ofLp (w j)) *
            (star (v.ofLp (w k₁)) * ∏ j ∈ univ.erase k₁, star (ψ.ofLp (w j))) =
          ∏ j : Fin (ℓ + 1), if j = k₁ then ((‖v.ofLp (w j)‖ ^ 2 : ℝ) : ℂ)
            else ((‖ψ.ofLp (w j)‖ ^ 2 : ℝ) : ℂ) := fun w => by
        rw [← Finset.mul_prod_erase univ _ (mem_univ k₁)]
        simp only [↓reduceIte]
        have hp : (∏ j ∈ univ.erase k₁, if j = k₁ then ((‖v.ofLp (w j)‖ ^ 2 : ℝ) : ℂ)
            else ((‖ψ.ofLp (w j)‖ ^ 2 : ℝ) : ℂ)) =
            ∏ j ∈ univ.erase k₁, (star (ψ.ofLp (w j)) * ψ.ofLp (w j)) := by
          refine prod_congr rfl fun j hj => ?_
          simp only [(mem_erase.mp hj).1, ↓reduceIte, Complex.star_def, Complex.conj_mul',
            Complex.ofReal_pow]
        have hv : star (v.ofLp (w k₁)) * v.ofLp (w k₁) = ((‖v.ofLp (w k₁)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [hp, Finset.prod_mul_distrib, ← hv]
        ring
      have hsum_eq : (∑ w : Fin (ℓ + 1) → α,
          (v.ofLp (w k₁) * ∏ j ∈ univ.erase k₁, ψ.ofLp (w j)) *
            (star (v.ofLp (w k₁)) * ∏ j ∈ univ.erase k₁, star (ψ.ofLp (w j)))) =
          ∑ w : Fin (ℓ + 1) → α, ∏ j : Fin (ℓ + 1),
 if j = k₁ then ((‖v.ofLp (w j)‖ ^ 2: ℝ): ℂ)
            else ((‖ψ.ofLp (w j)‖ ^ 2 : ℝ) : ℂ) := sum_congr rfl fun w _ => hrewrite w
      rw [hsum_eq]
      rw [← Fintype.prod_sum (fun (j : Fin (ℓ + 1)) (a : α) =>
 if j = k₁ then ((‖v.ofLp a‖ ^ 2: ℝ): ℂ) else ((‖ψ.ofLp a‖ ^ 2: ℝ): ℂ))]
      have hfactor : ∀ j : Fin (ℓ + 1),
          (∑ a : α, if j = k₁ then ((‖v.ofLp a‖ ^ 2 : ℝ) : ℂ) else ((‖ψ.ofLp a‖ ^ 2 : ℝ) : ℂ)) =
 if j = k₁ then ((‖v‖ ^ 2: ℝ): ℂ) else 1:= fun j => by
        split_ifs
        · rw [EuclideanSpace.norm_sq_eq]; norm_cast
        · have h := EuclideanSpace.norm_sq_eq ψ
          rw [hψ, one_pow] at h
          exact_mod_cast h.symm
      simp_rw [hfactor]
      rw [Finset.prod_eq_single k₁]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (mem_univ k₁) h
    · simp only [hk, ↓reduceIte, χ, Pi.star_apply, star_mul', star_prod]
      have hrewrite : ∀ w : Fin (ℓ + 1) → α,
          (v.ofLp (w k₂) * ∏ j ∈ univ.erase k₂, ψ.ofLp (w j)) *
            (star (v.ofLp (w k₁)) * ∏ j ∈ univ.erase k₁, star (ψ.ofLp (w j))) =
          ∏ j : Fin (ℓ + 1),
            if j = k₁ then star (v.ofLp (w j)) * ψ.ofLp (w j)
            else if j = k₂ then star (ψ.ofLp (w j)) * v.ofLp (w j)
            else ((‖ψ.ofLp (w j)‖ ^ 2 : ℝ) : ℂ) := fun w => by
        conv_rhs => rw [← Finset.mul_prod_erase univ _ (mem_univ k₁)]
        simp only [↓reduceIte]
        conv_rhs =>
          rw [← Finset.mul_prod_erase (univ.erase k₁) _ (mem_erase.mpr ⟨Ne.symm hk, mem_univ k₂⟩)]
        have hk21 : k₂ ≠ k₁ := Ne.symm hk
        simp only [hk21, ↓reduceIte]
        have h1 : ∏ j ∈ univ.erase k₁, star (ψ.ofLp (w j)) =
            star (ψ.ofLp (w k₂)) * ∏ j ∈ (univ.erase k₁).erase k₂, star (ψ.ofLp (w j)) := by
          rw [← Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm hk, mem_univ k₂⟩)]
        have h2 : ∏ j ∈ univ.erase k₂, ψ.ofLp (w j) =
            ψ.ofLp (w k₁) * ∏ j ∈ (univ.erase k₁).erase k₂, ψ.ofLp (w j) := by
          have heq_set : (univ.erase k₂).erase k₁ = (univ.erase k₁).erase k₂ := by
            ext j; simp [and_comm]
          rw [← Finset.mul_prod_erase _ _ (mem_erase.mpr ⟨hk, mem_univ k₁⟩), heq_set]
        have h3 : (∏ j ∈ (univ.erase k₁).erase k₂,
            if j = k₁ then star (v.ofLp (w j)) * ψ.ofLp (w j)
            else if j = k₂ then star (ψ.ofLp (w j)) * v.ofLp (w j)
            else ((‖ψ.ofLp (w j)‖ ^ 2 : ℝ) : ℂ)) =
            ∏ j ∈ (univ.erase k₁).erase k₂, (star (ψ.ofLp (w j)) * ψ.ofLp (w j)) := by
          refine prod_congr rfl fun j hj => ?_
          simp only [(mem_erase.mp (mem_erase.mp hj).2).1, (mem_erase.mp hj).1, ↓reduceIte,
            Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [h1, h2, h3, Finset.prod_mul_distrib]
        ring
      have hsum_eq : (∑ w : Fin (ℓ + 1) → α,
          (v.ofLp (w k₂) * ∏ j ∈ univ.erase k₂, ψ.ofLp (w j)) *
            (star (v.ofLp (w k₁)) * ∏ j ∈ univ.erase k₁, star (ψ.ofLp (w j)))) =
          ∑ w : Fin (ℓ + 1) → α, ∏ j : Fin (ℓ + 1),
            if j = k₁ then star (v.ofLp (w j)) * ψ.ofLp (w j)
            else if j = k₂ then star (ψ.ofLp (w j)) * v.ofLp (w j)
            else ((‖ψ.ofLp (w j)‖ ^ 2 : ℝ) : ℂ) := sum_congr rfl fun w _ => hrewrite w
      rw [hsum_eq]
      rw [← Fintype.prod_sum (fun (j : Fin (ℓ + 1)) (a : α) =>
        if j = k₁ then star (v.ofLp a) * ψ.ofLp a
        else if j = k₂ then star (ψ.ofLp a) * v.ofLp a
        else ((‖ψ.ofLp a‖ ^ 2 : ℝ) : ℂ))]
      refine Finset.prod_eq_zero (mem_univ k₂) ?_
      have hk21 : k₂ ≠ k₁ := Ne.symm hk
      simp only [hk21, ↓reduceIte]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
      exact (sum_congr rfl fun a _ => mul_comm _ _).trans horth
 -- Finish: `‖(ℓ+1)⁻¹ • ∑_k χ_k‖² = (ℓ+1)⁻² * (ℓ+1) * ‖v‖² = (ℓ+1)⁻¹ * ‖v‖²`.
  have hvec : WithLp.toLp 2 (symProjHead α ℓ *ᵥ (prodState v (tensorPower ψ ℓ)).ofLp) =
      WithLp.toLp 2 ((WithLp.ofLp (((((ℓ + 1 : ℝ) : ℂ)⁻¹) • ∑ k : Fin (ℓ + 1), χ k))) ∘
        consEquiv α ℓ) := by
    ext p
    have hp := hformula (consEquiv α ℓ p)
    rw [Equiv.symm_apply_apply] at hp
    have hsum_apply : (∑ k : Fin (ℓ + 1), χ k).ofLp (consEquiv α ℓ p) =
        ∑ k : Fin (ℓ + 1), (χ k).ofLp (consEquiv α ℓ p) := by
      simp [Finset.sum_apply]
    simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, hsum_apply, χ]
    exact hp
  have hnorm_eq : ‖WithLp.toLp 2 (symProjHead α ℓ *ᵥ (prodState v (tensorPower ψ ℓ)).ofLp)‖ ^ 2 =
      ‖(((ℓ + 1 : ℝ) : ℂ)⁻¹) • ∑ k : Fin (ℓ + 1), χ k‖ ^ 2 := by
    rw [hvec, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact (consEquiv α ℓ).sum_comp (fun w => ‖((((ℓ + 1 : ℝ) : ℂ)⁻¹) • ∑ k, χ k).ofLp w‖ ^ 2)
  rw [hnorm_eq, norm_smul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) + 1), inv_pow]
  have hsum_norm : ‖∑ k : Fin (ℓ + 1), χ k‖ ^ 2 = ((ℓ + 1 : ℝ)) * ‖v‖ ^ 2 := by
    have hre : ((‖∑ k : Fin (ℓ + 1), χ k‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (∑ k : Fin (ℓ + 1), χ k) (∑ k : Fin (ℓ + 1), χ k) := by
      simp [inner_self_eq_norm_sq_to_K]
    have hcalc : inner ℂ (∑ k : Fin (ℓ + 1), χ k) (∑ k : Fin (ℓ + 1), χ k) =
        (((ℓ + 1 : ℝ) * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_inner]
      simp_rw [inner_sum, hinner_χ]
      simp [sum_const, nsmul_eq_mul]
    exact_mod_cast (hre.trans hcalc)
  rw [hsum_norm]
  have h1 : ((ℓ : ℝ) + 1) ≠ 0 := by positivity
  field_simp [h1]

/-- Reflection `I - 2 |ψ⟩⟨ψ|` about unit vector `ψ` as a unitary matrix. -/
noncomputable def vecReflection {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : EuclideanSpace ℂ α) (hψ : ‖ψ‖ = 1) : unitaryGroup α ℂ :=
  ⟨1 - (2 : ℂ) • pureState ψ, by
    rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_sub, conjTranspose_one,
      Matrix.conjTranspose_smul, (posSemidef_pureState ψ).isHermitian.eq, star_ofNat]
    have hsq : pureState ψ * pureState ψ = pureState ψ := by
      ext u v; simp only [Matrix.mul_apply, pureState_apply]
      have hnorm : (∑ w : α, star (ψ.ofLp w) * ψ.ofLp w) = 1 := by
        have h := EuclideanSpace.norm_sq_eq ψ; rw [hψ, one_pow] at h
        have hc : ((∑ w : α, ‖ψ.ofLp w‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h.symm
        rw [Complex.ofReal_sum] at hc
        convert hc using 1
        refine sum_congr rfl fun w _ => ?_
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      calc ∑ w : α, ψ.ofLp u * star (ψ.ofLp w) * (ψ.ofLp w * star (ψ.ofLp v))
          = ψ.ofLp u * (∑ w : α, star (ψ.ofLp w) * ψ.ofLp w) * star (ψ.ofLp v) := by
            rw [Finset.mul_sum, Finset.sum_mul]; refine sum_congr rfl fun _ _ => by ring
        _ = ψ.ofLp u * star (ψ.ofLp v) := by rw [hnorm, mul_one]
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hsq, smul_smul]
    ext u v; simp; ring⟩

/-- Matrix value of `vecReflection ψ hψ`. -/
theorem vecReflection_val {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : EuclideanSpace ℂ α) (hψ : ‖ψ‖ = 1) :
    (vecReflection ψ hψ : Matrix α α ℂ) = 1 - (2 : ℂ) • pureState ψ := by
  rfl

/-- `vecReflection` is Hermitian. -/
theorem vecReflection_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : EuclideanSpace ℂ α) (hψ : ‖ψ‖ = 1) :
    (vecReflection ψ hψ : Matrix α α ℂ)ᴴ = (vecReflection ψ hψ : Matrix α α ℂ) := by
  simp [vecReflection_val, (posSemidef_pureState ψ).isHermitian.eq]

/-- `vecReflection` is involutive. -/
theorem vecReflection_mul_self {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : EuclideanSpace ℂ α) (hψ : ‖ψ‖ = 1) :
    (vecReflection ψ hψ : Matrix α α ℂ) * (vecReflection ψ hψ : Matrix α α ℂ) = 1 := by
  have hu := mem_unitaryGroup_iff.mp (vecReflection ψ hψ).2
  rwa [Matrix.star_eq_conjTranspose, vecReflection_conjTranspose] at hu

/-- Reflection `I - 2 Π_{Sym^{ℓ+1}}` on `α × (Fin ℓ → α)` as a unitary matrix. -/
noncomputable def symReflection (α : Type*) [Fintype α] [DecidableEq α] (ℓ : ℕ) :
    unitaryGroup (α × (Fin ℓ → α)) ℂ :=
  ⟨1 - (2 : ℂ) • symProjHead α ℓ, by
    have hH : (symProjHead α ℓ)ᴴ = symProjHead α ℓ := by
      simp [symProjHead, conjTranspose_submatrix, symProj_conjTranspose]
    have h2 : symProjHead α ℓ * symProjHead α ℓ = symProjHead α ℓ := by
      simp [symProjHead, submatrix_mul_equiv, symProj_mul_self]
    rw [mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_sub, conjTranspose_one,
      Matrix.conjTranspose_smul, hH, star_ofNat]
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, h2, smul_smul]
    ext u v; simp; ring⟩

/-- `symReflection` is Hermitian. -/
theorem symReflection_conjTranspose (α : Type*) [Fintype α] [DecidableEq α] (ℓ : ℕ) :
    ((symReflection α ℓ).val)ᴴ = (symReflection α ℓ).val := by
  change (1 - (2 : ℂ) • symProjHead α ℓ)ᴴ = 1 - (2 : ℂ) • symProjHead α ℓ
  simp [symProjHead, conjTranspose_submatrix, symProj_conjTranspose]

/-- **Single-query symmetric-subspace vector bound** (for any entangled algorithm state `Φ`):
`‖((R_ψ ⊗ I_W) - (R_{Sym^{ℓ+1}} ⊗ I_W)) (Φ ⊗ ψ^{⊗ ℓ})‖ ≤ (2 / √(ℓ + 1)) * ‖Φ‖`. -/
theorem norm_vecReflection_sub_symReflection_le {α W : Type*} [Fintype α] [DecidableEq α]
    [Fintype W] [DecidableEq W] {ψ : EuclideanSpace ℂ α} (hψ : ‖ψ‖ = 1) (ℓ : ℕ)
    (Φ : EuclideanSpace ℂ (α × W)) :
    let R₀ : Matrix ((α × (Fin ℓ → α)) × W) ((α × (Fin ℓ → α)) × W) ℂ :=
      ((vecReflection ψ hψ : Matrix α α ℂ) ⊗ₖ (1 : Matrix (Fin ℓ → α) (Fin ℓ → α) ℂ)) ⊗ₖ
        (1 : Matrix W W ℂ)
    let R₁ : Matrix ((α × (Fin ℓ → α)) × W) ((α × (Fin ℓ → α)) × W) ℂ :=
      (symReflection α ℓ : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix W W ℂ)
    let state : EuclideanSpace ℂ ((α × (Fin ℓ → α)) × W) :=
      WithLp.toLp 2 fun p => Φ.ofLp (p.1.1, p.2) * (tensorPower ψ ℓ).ofLp p.1.2
    ‖WithLp.toLp 2 ((R₀ - R₁) *ᵥ state.ofLp)‖ ≤ 2 / Real.sqrt ((ℓ : ℝ) + 1) * ‖Φ‖ := by
  intro R₀ R₁ state
 -- For each `w: W`, slice `Φ_w: EuclideanSpace ℂ α:= fun a => Φ (a, w)`.
 -- Decompose `Φ_w = c_w • ψ + v_w` with `⟪ψ, v_w⟫ = 0` and `‖v_w‖² ≤ ‖Φ_w‖²`.
 -- On `ψ ⊗ ψ^{⊗ ℓ}`, `R₀` and `R₁` both give `-ψ ⊗ ψ^{⊗ ℓ}`, so difference is `0`.
 -- On `v_w ⊗ ψ^{⊗ ℓ}`, `R₀ - R₁ = 2 * symProjHead`, so squared norm is `4 / (ℓ + 1) * ‖v_w‖²`.
  have hslice : ∀ w : W,
      let φw : EuclideanSpace ℂ α := WithLp.toLp 2 fun a => Φ.ofLp (a, w)
      ‖WithLp.toLp 2 ((((vecReflection ψ hψ : Matrix α α ℂ) ⊗ₖ
          (1 : Matrix (Fin ℓ → α) (Fin ℓ → α) ℂ)) -
          (symReflection α ℓ : Matrix _ _ ℂ)) *ᵥ
        (prodState φw (tensorPower ψ ℓ)).ofLp)‖ ^ 2 ≤
      4 / ((ℓ : ℝ) + 1) * ‖φw‖ ^ 2 := by
    intro w φw
    let c : ℂ := inner ℂ ψ φw
    let v : EuclideanSpace ℂ α := φw - c • ψ
    have hv_orth : inner ℂ ψ v = 0 := by
      simp [v, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ, c]
    have hpyth : ‖φw‖ ^ 2 = ‖c‖ ^ 2 + ‖v‖ ^ 2 := by
      have h1 : φw = c • ψ + v := by simp [v]
      have horth' : inner ℂ (c • ψ) v = 0 := by simp [inner_smul_left, hv_orth]
      have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • ψ) v horth'
      rw [← h1, norm_smul, hψ, mul_one] at h2
      linarith
    have hv_le : ‖v‖ ^ 2 ≤ ‖φw‖ ^ 2 := by linarith [sq_nonneg ‖c‖]
    have hdiff_mat :
        ((vecReflection ψ hψ : Matrix α α ℂ) ⊗ₖ (1 : Matrix (Fin ℓ → α) (Fin ℓ → α) ℂ)) -
          (symReflection α ℓ : Matrix _ _ ℂ) =
        (2 : ℂ) • (symProjHead α ℓ - (pureState ψ ⊗ₖ (1 : Matrix (Fin ℓ → α) (Fin ℓ → α) ℂ))) := by
      ext p q
      simp only [vecReflection, symReflection, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2] <;> ring
 -- Evaluate on `φw = c • ψ + v`:
    have hkill : (symProjHead α ℓ - (pureState ψ ⊗ₖ (1 : Matrix (Fin ℓ → α) (Fin ℓ → α) ℂ))) *ᵥ
        (prodState ψ (tensorPower ψ ℓ)).ofLp = 0 := by
      rw [sub_mulVec, sub_eq_zero]
      have h1 : symProjHead α ℓ *ᵥ (prodState ψ (tensorPower ψ ℓ)).ofLp =
          (prodState ψ (tensorPower ψ ℓ)).ofLp := by
        have hcomp := symProj_mulVec_tensorPower ψ (ℓ + 1)
        ext p
        have h := congrFun hcomp (consEquiv α ℓ p)
        simp only [mulVec, dotProduct, symProjHead, submatrix_apply, tensorPower,
          prodState_apply] at h ⊢
        have hcons :
            (∑ i : α × (Fin ℓ → α), symProj α (ℓ + 1) (consEquiv α ℓ p) (consEquiv α ℓ i) *
              (ψ.ofLp i.1 * ∏ x : Fin ℓ, ψ.ofLp (i.2 x))) =
            ∑ z : Fin (ℓ + 1) → α, symProj α (ℓ + 1) (consEquiv α ℓ p) z *
              ∏ x : Fin (ℓ + 1), ψ.ofLp (z x) := by
          refine (sum_congr rfl fun i _ => ?_).trans ((consEquiv α ℓ).sum_comp _)
          simp [consEquiv, Fin.prod_univ_succ]
        rw [hcons, h]
        simp [consEquiv, Fin.prod_univ_succ]
      have h2 : (pureState ψ ⊗ₖ (1 : Matrix (Fin ℓ → α) (Fin ℓ → α) ℂ)) *ᵥ
          (prodState ψ (tensorPower ψ ℓ)).ofLp = (prodState ψ (tensorPower ψ ℓ)).ofLp := by
        ext p
        simp only [mulVec, dotProduct, kroneckerMap_apply, pureState_apply, Matrix.one_apply,
          prodState_apply, Fintype.sum_prod_type]
        have hnorm : (∑ a : α, star (ψ.ofLp a) * ψ.ofLp a) = 1 := by
          have h := EuclideanSpace.norm_sq_eq ψ; rw [hψ, one_pow] at h
          have hc : ((∑ a : α, ‖ψ.ofLp a‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h.symm
          rw [Complex.ofReal_sum] at hc
          convert hc using 1
          refine sum_congr rfl fun a _ => ?_
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have hinner : ∀ a : α,
            (∑ u : Fin ℓ → α, ψ.ofLp p.1 * star (ψ.ofLp a) * (if p.2 = u then 1 else 0) *
              (ψ.ofLp a * (tensorPower ψ ℓ).ofLp u)) =
            ψ.ofLp p.1 * (star (ψ.ofLp a) * ψ.ofLp a) * (tensorPower ψ ℓ).ofLp p.2 := fun a => by
          rw [sum_eq_single p.2]
          · simp; ring
          · intro u _ hu; simp [Ne.symm hu]
          · intro h; exact absurd (mem_univ _) h
        simp_rw [hinner]
        rw [← Finset.sum_mul, ← Finset.mul_sum, hnorm, mul_one]
      rw [h1, h2]
    have hkill_v : (pureState ψ ⊗ₖ (1 : Matrix (Fin ℓ → α) (Fin ℓ → α) ℂ)) *ᵥ
        (prodState v (tensorPower ψ ℓ)).ofLp = 0 := by
      ext p
      simp only [mulVec, dotProduct, kroneckerMap_apply, pureState_apply, Matrix.one_apply,
        prodState_apply, Fintype.sum_prod_type, Pi.zero_apply]
      have hinner : ∀ a : α,
          (∑ u : Fin ℓ → α, ψ.ofLp p.1 * star (ψ.ofLp a) * (if p.2 = u then 1 else 0) *
            (v.ofLp a * (tensorPower ψ ℓ).ofLp u)) =
          ψ.ofLp p.1 * (star (ψ.ofLp a) * v.ofLp a) * (tensorPower ψ ℓ).ofLp p.2 := fun a => by
        rw [sum_eq_single p.2]
        · simp; ring
        · intro u _ hu; simp [Ne.symm hu]
        · intro h; exact absurd (mem_univ _) h
      simp_rw [hinner]
      have h0 : (∑ a : α, star (ψ.ofLp a) * v.ofLp a) = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hv_orth
        exact (sum_congr rfl fun a _ => mul_comm _ _).trans hv_orth
      rw [← Finset.sum_mul, ← Finset.mul_sum, h0, mul_zero, zero_mul]
    have hdecomp : (prodState φw (tensorPower ψ ℓ)).ofLp =
        c • (prodState ψ (tensorPower ψ ℓ)).ofLp + (prodState v (tensorPower ψ ℓ)).ofLp := by
      ext p
      simp [prodState_apply, v, c]
      ring
    rw [hdiff_mat, hdecomp, smul_mulVec, mulVec_add, mulVec_smul, hkill, smul_zero, zero_add,
      sub_mulVec, hkill_v, sub_zero]
    have hnorm_smul :
        ‖WithLp.toLp 2 ((2 : ℂ) • (symProjHead α ℓ *ᵥ (prodState v (tensorPower ψ ℓ)).ofLp))‖ ^ 2 =
        4 * ‖WithLp.toLp 2 (symProjHead α ℓ *ᵥ (prodState v (tensorPower ψ ℓ)).ofLp)‖ ^ 2 := by
      have h : WithLp.toLp 2 ((2 : ℂ) • (symProjHead α ℓ *ᵥ (prodState v (tensorPower ψ ℓ)).ofLp)) =
          (2 : ℂ) • WithLp.toLp 2 (symProjHead α ℓ *ᵥ (prodState v (tensorPower ψ ℓ)).ofLp) := rfl
      rw [h, norm_smul, mul_pow]
      norm_num
    rw [hnorm_smul, norm_symProjHead_perp_sq hψ hv_orth ℓ]
    have hpos : 0 ≤ (4 : ℝ) / ((ℓ : ℝ) + 1) := by positivity
    calc 4 * (((ℓ : ℝ) + 1)⁻¹ * ‖v‖ ^ 2) = 4 / ((ℓ : ℝ) + 1) * ‖v‖ ^ 2 := by ring
      _ ≤ 4 / ((ℓ : ℝ) + 1) * ‖φw‖ ^ 2 := mul_le_mul_of_nonneg_left hv_le hpos
 -- Sum over `w: W` and take square roots.
  have hsq : ‖WithLp.toLp 2 ((R₀ - R₁) *ᵥ state.ofLp)‖ ^ 2 ≤ 4 / ((ℓ : ℝ) + 1) * ‖Φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    have hΦ_sq : ‖Φ‖ ^ 2 = ∑ w : W, ‖WithLp.toLp 2 (fun a => Φ.ofLp (a, w))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
    rw [hΦ_sq, Finset.mul_sum]
    refine sum_le_sum fun w _ => ?_
    have hblock : ∀ p : α × (Fin ℓ → α),
        ((R₀ - R₁) *ᵥ state.ofLp) (p, w) =
        ((((vecReflection ψ hψ : Matrix α α ℂ) ⊗ₖ (1 : Matrix (Fin ℓ → α) (Fin ℓ → α) ℂ)) -
          (symReflection α ℓ : Matrix _ _ ℂ)) *ᵥ
          (prodState (WithLp.toLp 2 fun a => Φ.ofLp (a, w)) (tensorPower ψ ℓ)).ofLp) p :=
        fun p => by
      rw [sub_mulVec, sub_mulVec]
      simp only [R₀, R₁, Pi.sub_apply, mulVec, dotProduct, kroneckerMap_apply,
        Matrix.one_apply, state, prodState_apply, Fintype.sum_prod_type]
      congr 1 <;>
      · refine sum_congr rfl fun a _ => sum_congr rfl fun u _ => ?_
        rw [sum_eq_single w]
        · simp
        · intro w' _ hw'; simp [Ne.symm hw']
        · intro h; exact absurd (mem_univ _) h
    have hnorm_w :
        (∑ p : α × (Fin ℓ → α), ‖((R₀ - R₁) *ᵥ state.ofLp) (p, w)‖ ^ 2) =
        ‖WithLp.toLp 2 ((((vecReflection ψ hψ : Matrix α α ℂ) ⊗ₖ
          (1 : Matrix (Fin ℓ → α) (Fin ℓ → α) ℂ)) -
          (symReflection α ℓ : Matrix _ _ ℂ)) *ᵥ
          (prodState (WithLp.toLp 2 fun a => Φ.ofLp (a, w)) (tensorPower ψ ℓ)).ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact sum_congr rfl fun p _ => by rw [hblock p]
    rw [hnorm_w]
    exact hslice w
  have hsqrt := Real.le_sqrt_of_sq_le hsq
  have h4 : Real.sqrt (4 / ((ℓ : ℝ) + 1) * ‖Φ‖ ^ 2) = 2 / Real.sqrt ((ℓ : ℝ) + 1) * ‖Φ‖ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_sq (norm_nonneg _)]
  rwa [h4] at hsqrt

/-- **Symmetric-subspace reflection approximation**:
simulating `Q` queries to the reflection `P_|ψ⟩` using `ℓ` copies of `|ψ⟩` and the symmetric
reflection `R_{Sym^{ℓ+1}}` has trace distance at most `2 Q / √(ℓ + 1)`. -/
theorem symReflection_traceDistance_le {α W : Type*} [Fintype α] [DecidableEq α] [Fintype W]
[DecidableEq W]
    {ψ : EuclideanSpace ℂ α} (hψ : ‖ψ‖ = 1) (ℓ Q : ℕ)
    (U : ℕ → EuclideanSpace ℂ ((α × (Fin ℓ → α)) × W) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((α × (Fin ℓ → α)) × W))
    (hU_sim : ∀ (t : ℕ) (Φ : EuclideanSpace ℂ (α × W)),
      ∃ Φ' : EuclideanSpace ℂ (α × W),
        U t (WithLp.toLp 2 fun p => Φ.ofLp (p.1.1, p.2) * (tensorPower ψ ℓ).ofLp p.1.2) =
          WithLp.toLp 2 fun p => Φ'.ofLp (p.1.1, p.2) * (tensorPower ψ ℓ).ofLp p.1.2)
    {Φ₀ : EuclideanSpace ℂ (α × W)} (hΦ₀ : ‖Φ₀‖ = 1) :
    let R₀ : EuclideanSpace ℂ ((α × (Fin ℓ → α)) × W) →ₗᵢ[ℂ]
        EuclideanSpace ℂ ((α × (Fin ℓ → α)) × W) :=
      (unitaryEquiv ⟨((vecReflection ψ hψ : Matrix α α ℂ) ⊗ₖ (1 : Matrix (Fin ℓ → α) _ ℂ)) ⊗ₖ
        (1 : Matrix W W ℂ),
        kronecker_mem_unitary (kronecker_mem_unitary (vecReflection ψ hψ).2 (one_mem _))
          (one_mem _)⟩).toLinearIsometry
    let R₁ : EuclideanSpace ℂ ((α × (Fin ℓ → α)) × W) →ₗᵢ[ℂ]
        EuclideanSpace ℂ ((α × (Fin ℓ → α)) × W) :=
      (unitaryEquiv ⟨(symReflection α ℓ : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix W W ℂ),
        kronecker_mem_unitary (symReflection α ℓ).2 (one_mem _)⟩).toLinearIsometry
    let init : EuclideanSpace ℂ ((α × (Fin ℓ → α)) × W) :=
      WithLp.toLp 2 fun p => Φ₀.ofLp (p.1.1, p.2) * (tensorPower ψ ℓ).ofLp p.1.2
    let run : (EuclideanSpace ℂ ((α × (Fin ℓ → α)) × W) →ₗᵢ[ℂ] _) → ℕ → _ :=
      fun O k => Nat.rec (U 0 init) (fun j st => U (j + 1) (O st)) k
    traceDistance (pureState (run R₀ Q)) (pureState (run R₁ Q)) ≤
      2 * (Q : ℝ) / Real.sqrt ((ℓ : ℝ) + 1) := by
  intro R₀ R₁ init run
 -- First show `run R₀ j` always factors as `Φ_j ⊗ ψ^{⊗ ℓ}` with `‖Φ_j‖ = 1`.
  have hinit_norm : ‖init‖ = 1 := by
    have hsq : ‖init‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [init, norm_mul, mul_pow, Fintype.sum_prod_type]
      have h1 : ∀ a : α, ∀ u : Fin ℓ → α,
          (∑ w : W, ‖Φ₀.ofLp (a, w)‖ ^ 2 * ‖(tensorPower ψ ℓ).ofLp u‖ ^ 2) =
          (∑ w : W, ‖Φ₀.ofLp (a, w)‖ ^ 2) * ‖(tensorPower ψ ℓ).ofLp u‖ ^ 2 := fun _ _ => by
        rw [Finset.sum_mul]
      simp_rw [h1, ← Finset.mul_sum]
      have hΦsq : (∑ a : α, ∑ w : W, ‖Φ₀.ofLp (a, w)‖ ^ 2) = 1 := by
        have h := EuclideanSpace.norm_sq_eq Φ₀
        rw [Fintype.sum_prod_type, hΦ₀, one_pow] at h
        exact h.symm
      have hψsq : (∑ u : Fin ℓ → α, ‖(tensorPower ψ ℓ).ofLp u‖ ^ 2) = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, norm_tensorPower, hψ, one_pow, one_pow]
      rw [← Finset.sum_mul, hΦsq, hψsq, one_mul]
    nlinarith [norm_nonneg init]
  have hfactor : ∀ j : ℕ, ∃ Φ : EuclideanSpace ℂ (α × W), ‖Φ‖ = 1 ∧
      run R₀ j = WithLp.toLp 2 fun p => Φ.ofLp (p.1.1, p.2) * (tensorPower ψ ℓ).ofLp p.1.2 := by
    intro j
    induction j with
    | zero =>
      obtain ⟨Φ, hΦ⟩ := hU_sim 0 Φ₀
      refine ⟨Φ, ?_, hΦ⟩
      have hn : ‖run R₀ 0‖ = 1 := by simpa [run] using ((U 0).norm_map init).trans hinit_norm
      have hsq : ‖WithLp.toLp 2 (fun p : (α × (Fin ℓ → α)) × W =>
          Φ.ofLp (p.1.1, p.2) * (tensorPower ψ ℓ).ofLp p.1.2)‖ ^ 2 = ‖Φ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        simp only [norm_mul, mul_pow, Fintype.sum_prod_type]
        have h1 : ∀ a u, (∑ w : W, ‖Φ.ofLp (a, w)‖ ^ 2 * ‖(tensorPower ψ ℓ).ofLp u‖ ^ 2) =
            (∑ w : W, ‖Φ.ofLp (a, w)‖ ^ 2) * ‖(tensorPower ψ ℓ).ofLp u‖ ^ 2 := fun _ _ => by
          rw [Finset.sum_mul]
        simp_rw [h1, ← Finset.mul_sum]
        have hψsq : (∑ u : Fin ℓ → α, ‖(tensorPower ψ ℓ).ofLp u‖ ^ 2) = 1 := by
          rw [← EuclideanSpace.norm_sq_eq, norm_tensorPower, hψ, one_pow, one_pow]
        have hΦsq : (∑ a : α, ∑ w : W, ‖Φ.ofLp (a, w)‖ ^ 2) = ‖Φ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        rw [← Finset.sum_mul, hψsq, mul_one, hΦsq]
      change ‖U 0 init‖ = 1 at hn
      simp only [init] at hn
      rw [hΦ] at hn
      rw [hn, one_pow] at hsq
      nlinarith [norm_nonneg Φ]
    | succ j ih =>
      obtain ⟨Φ, hΦ1, hΦeq⟩ := ih
      let Φ' : EuclideanSpace ℂ (α × W) :=
        WithLp.toLp 2 fun q => ((vecReflection ψ hψ : Matrix α α ℂ) *ᵥ
          fun a => Φ.ofLp (a, q.2)) q.1
      have hR₀ : R₀ (run R₀ j) =
          WithLp.toLp 2 fun p => Φ'.ofLp (p.1.1, p.2) * (tensorPower ψ ℓ).ofLp p.1.2 := by
        rw [hΦeq]
        ext p
        simp only [R₀, LinearIsometryEquiv.coe_toLinearIsometry, unitaryEquiv_apply, mulVec,
          dotProduct, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Φ']
        have hsum : ∀ a : α, ∀ u : Fin ℓ → α,
            (∑ w : W, (vecReflection ψ hψ : Matrix α α ℂ) p.1.1 a *
              (if p.1.2 = u then 1 else 0) * (if p.2 = w then 1 else 0) *
              (Φ.ofLp (a, w) * (tensorPower ψ ℓ).ofLp u)) =
            (vecReflection ψ hψ : Matrix α α ℂ) p.1.1 a * (if p.1.2 = u then 1 else 0) *
              Φ.ofLp (a, p.2) * (tensorPower ψ ℓ).ofLp u := fun a u => by
          rw [sum_eq_single p.2]
          · simp only [↓reduceIte, mul_one]; ring
          · intro w _ hw; simp [Ne.symm hw]
          · intro h; exact absurd (mem_univ _) h
        simp_rw [hsum]
        have hsum2 : ∀ a : α,
            (∑ u : Fin ℓ → α, (vecReflection ψ hψ : Matrix α α ℂ) p.1.1 a *
              (if p.1.2 = u then 1 else 0) * Φ.ofLp (a, p.2) * (tensorPower ψ ℓ).ofLp u) =
            (vecReflection ψ hψ : Matrix α α ℂ) p.1.1 a * Φ.ofLp (a, p.2) *
              (tensorPower ψ ℓ).ofLp p.1.2 := fun a => by
          rw [sum_eq_single p.1.2]
          · simp
          · intro u _ hu; simp [Ne.symm hu]
          · intro h; exact absurd (mem_univ _) h
        simp_rw [hsum2, ← Finset.sum_mul]
      obtain ⟨Φ'', hΦ''⟩ := hU_sim (j + 1) Φ'
      refine ⟨Φ'', ?_, by change U (j + 1) (R₀ (run R₀ j)) = _; rw [hR₀, hΦ'']⟩
      have hn : ‖run R₀ (j + 1)‖ = 1 := by
        have hrec : ∀ k, ‖run R₀ k‖ = 1 := fun k => by
          induction k with
          | zero => simpa [run] using ((U 0).norm_map init).trans hinit_norm
          | succ k ihk =>
            change ‖U (k + 1) (R₀ (run R₀ k))‖ = 1
            rw [LinearIsometryEquiv.norm_map, R₀.norm_map, ihk]
        exact hrec (j + 1)
      have heq_j : run R₀ (j + 1) =
          WithLp.toLp 2 fun p => Φ''.ofLp (p.1.1, p.2) * (tensorPower ψ ℓ).ofLp p.1.2 := by
        change U (j + 1) (R₀ (run R₀ j)) = _; rw [hR₀, hΦ'']
      have hsq : ‖WithLp.toLp 2 (fun p : (α × (Fin ℓ → α)) × W =>
          Φ''.ofLp (p.1.1, p.2) * (tensorPower ψ ℓ).ofLp p.1.2)‖ ^ 2 = ‖Φ''‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        simp only [norm_mul, mul_pow, Fintype.sum_prod_type]
        have h1 : ∀ a u, (∑ w : W, ‖Φ''.ofLp (a, w)‖ ^ 2 * ‖(tensorPower ψ ℓ).ofLp u‖ ^ 2) =
            (∑ w : W, ‖Φ''.ofLp (a, w)‖ ^ 2) * ‖(tensorPower ψ ℓ).ofLp u‖ ^ 2 := fun _ _ => by
          rw [Finset.sum_mul]
        simp_rw [h1, ← Finset.mul_sum]
        have hψsq : (∑ u : Fin ℓ → α, ‖(tensorPower ψ ℓ).ofLp u‖ ^ 2) = 1 := by
          rw [← EuclideanSpace.norm_sq_eq, norm_tensorPower, hψ, one_pow, one_pow]
        have hΦsq : (∑ a : α, ∑ w : W, ‖Φ''.ofLp (a, w)‖ ^ 2) = ‖Φ''‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        rw [← Finset.sum_mul, hψsq, mul_one, hΦsq]
      rw [heq_j] at hn; rw [hn, one_pow] at hsq
      nlinarith [norm_nonneg Φ'']
 -- Hybrid bound: `‖run R₀ Q - run R₁ Q‖ ≤ 2 * Q / √(ℓ + 1)`.
  have hnorm_bound : ∀ k : ℕ, ‖run R₀ k - run R₁ k‖ ≤ 2 * (k : ℝ) / Real.sqrt ((ℓ : ℝ) + 1) := by
    intro k
    induction k with
    | zero => simp [run]
    | succ k ih =>
      have hrw : run R₀ (k + 1) - run R₁ (k + 1) = U (k + 1) (R₀ (run R₀ k) - R₁ (run R₁ k)) := by
        change U (k + 1) (R₀ (run R₀ k)) - U (k + 1) (R₁ (run R₁ k)) = _
        rw [map_sub]
      rw [hrw, LinearIsometryEquiv.norm_map]
      obtain ⟨Φ, hΦ1, hΦeq⟩ := hfactor k
      have hstep := norm_vecReflection_sub_symReflection_le hψ ℓ Φ
      rw [hΦ1, mul_one] at hstep
      have hdiff : ‖R₀ (run R₀ k) - R₁ (run R₀ k)‖ ≤ 2 / Real.sqrt ((ℓ : ℝ) + 1) := by
        rw [hΦeq]
        have hveq : R₀ (WithLp.toLp 2 fun p => Φ.ofLp (p.1.1, p.2) * (tensorPower ψ ℓ).ofLp p.1.2) -
            R₁ (WithLp.toLp 2 fun p => Φ.ofLp (p.1.1, p.2) * (tensorPower ψ ℓ).ofLp p.1.2) =
            WithLp.toLp 2 ((((vecReflection ψ hψ : Matrix α α ℂ) ⊗ₖ (1 : Matrix (Fin ℓ → α) _ ℂ)) ⊗ₖ
              (1 : Matrix W W ℂ) -
              ((symReflection α ℓ : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix W W ℂ))) *ᵥ
              (WithLp.toLp 2 fun p =>
                Φ.ofLp (p.1.1, p.2) * (tensorPower ψ ℓ).ofLp p.1.2).ofLp) := by
          ext p
          simp [R₀, R₁, unitaryEquiv_apply, sub_mulVec]
        rw [hveq]
        exact hstep
      calc ‖R₀ (run R₀ k) - R₁ (run R₁ k)‖
          ≤ ‖R₀ (run R₀ k) - R₁ (run R₀ k)‖ + ‖R₁ (run R₀ k) - R₁ (run R₁ k)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖R₀ (run R₀ k) - R₁ (run R₀ k)‖ + ‖run R₀ k - run R₁ k‖ := by
            rw [← map_sub, R₁.norm_map]
        _ ≤ 2 / Real.sqrt ((ℓ : ℝ) + 1) + 2 * (k : ℝ) / Real.sqrt ((ℓ : ℝ) + 1) := by linarith
        _ = 2 * ((k + 1 : ℕ) : ℝ) / Real.sqrt ((ℓ : ℝ) + 1) := by push_cast; ring
  have hnorm_R₀ : ‖run R₀ Q‖ = 1 := by
    obtain ⟨Φ, hΦ1, hΦeq⟩ := hfactor Q
    rw [hΦeq]
    have hsq : ‖WithLp.toLp 2 (fun p : (α × (Fin ℓ → α)) × W =>
        Φ.ofLp (p.1.1, p.2) * (tensorPower ψ ℓ).ofLp p.1.2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [norm_mul, mul_pow, Fintype.sum_prod_type]
      have h1 : ∀ a u, (∑ w : W, ‖Φ.ofLp (a, w)‖ ^ 2 * ‖(tensorPower ψ ℓ).ofLp u‖ ^ 2) =
          (∑ w : W, ‖Φ.ofLp (a, w)‖ ^ 2) * ‖(tensorPower ψ ℓ).ofLp u‖ ^ 2 := fun _ _ => by
        rw [Finset.sum_mul]
      simp_rw [h1, ← Finset.mul_sum]
      have hψsq : (∑ u : Fin ℓ → α, ‖(tensorPower ψ ℓ).ofLp u‖ ^ 2) = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, norm_tensorPower, hψ, one_pow, one_pow]
      have hΦsq : (∑ a : α, ∑ w : W, ‖Φ.ofLp (a, w)‖ ^ 2) = 1 := by
        have h := EuclideanSpace.norm_sq_eq Φ
        rw [Fintype.sum_prod_type, hΦ1, one_pow] at h
        exact h.symm
      rw [← Finset.sum_mul, hΦsq, hψsq, one_mul]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun p : (α × (Fin ℓ → α)) × W =>
        Φ.ofLp (p.1.1, p.2) * (tensorPower ψ ℓ).ofLp p.1.2))]
  have hnorm_R₁ : ‖run R₁ Q‖ = 1 := by
    have hrec : ∀ k, ‖run R₁ k‖ = 1 := fun k => by
      induction k with
      | zero => simpa [run] using ((U 0).norm_map init).trans hinit_norm
      | succ k ihk =>
        change ‖U (k + 1) (R₁ (run R₁ k))‖ = 1
        rw [LinearIsometryEquiv.norm_map, R₁.norm_map, ihk]
    exact hrec Q
  exact (traceDistance_pureState_le_norm_sub hnorm_R₀ hnorm_R₁).trans (hnorm_bound Q)

/-! ### Variable-copy refinement () -/

/-- The variable-copy register `Sym^{< N} H = ⊕_{k < N} H^{⊗ k}`. -/
abbrev VarCopies (α : Type*) (N : ℕ) := Σ k : Fin N, Fin k.val → α

/-- Variable-copy reflection `Sym^{*+1}`: in sector `k: Fin N`, reflects about
`Sym^{k+1} H` on the query register joined with the `k` copies in `VarCopies α N`. -/
noncomputable def varSymReflection (α : Type*) [Fintype α] [DecidableEq α] (N : ℕ) :
    unitaryGroup (α × VarCopies α N) ℂ :=
  ⟨Matrix.of fun p q =>
 if h: p.2.1 = q.2.1 then
      (symReflection α p.2.1.val : Matrix _ _ ℂ) (p.1, p.2.2) (q.1, h ▸ q.2.2)
    else 0, by
    rw [mem_unitaryGroup_iff]
    ext p r
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply]
    by_cases hpr : p.2.1 = r.2.1
    · rcases p with ⟨pa, ⟨pk, pu⟩⟩
      rcases r with ⟨ra, ⟨rk, ru⟩⟩
      dsimp only at hpr ⊢
      subst hpr
      have hsum : (∑ q : α × VarCopies α N,
          (if h : pk = q.2.1 then
            (symReflection α pk.val : Matrix _ _ ℂ) (pa, pu) (q.1, h ▸ q.2.2) else 0) *
          star (if h : pk = q.2.1 then
            (symReflection α pk.val : Matrix _ _ ℂ) (ra, ru) (q.1, h ▸ q.2.2) else 0)) =
          ∑ q : α × (Fin pk.val → α),
            (symReflection α pk.val : Matrix _ _ ℂ) (pa, pu) q *
            star ((symReflection α pk.val : Matrix _ _ ℂ) (ra, ru) q) := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_sigma]
        rw [Finset.sum_comm, sum_eq_single pk]
        · simp only [↓reduceDIte]
          exact (Fintype.sum_prod_type (fun q : α × (Fin pk.val → α) =>
            (symReflection α pk.val : Matrix _ _ ℂ) (pa, pu) q *
            star ((symReflection α pk.val : Matrix _ _ ℂ) (ra, ru) q))).symm
        · intro k _ hk
          have h0 : ∀ a : α, ∀ u : Fin k.val → α,
              (if h : pk = k then
                (symReflection α pk.val : Matrix _ _ ℂ) (pa, pu) (a, h ▸ u) else 0) = 0 :=
            fun _ _ => by simp [Ne.symm hk]
          simp [h0]
        · intro h; exact absurd (mem_univ _) h
      rw [hsum]
      have hu := congrFun (congrFun ((mem_unitaryGroup_iff).mp (symReflection α pk.val).2)
        (pa, pu)) (ra, ru)
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] at hu
      rw [hu]
      simp
    · simp only [show p ≠ r from fun h => hpr (congrArg (fun x => x.2.1) h), ↓reduceIte]
      refine sum_eq_zero fun q _ => ?_
      by_cases hpq : p.2.1 = q.2.1
      · have hrq : r.2.1 ≠ q.2.1 := fun h => hpr (hpq.trans h.symm)
        simp [hpq, hrq]
      · simp [hpq]⟩

/-- `varSymReflection` is block-diagonal in copy count `k: Fin N`. -/
theorem varSymReflection_apply {α : Type*} [Fintype α] [DecidableEq α] (N : ℕ)
    (p q : α × VarCopies α N) :
    (varSymReflection α N : Matrix _ _ ℂ) p q =
 if h: p.2.1 = q.2.1 then
        (symReflection α p.2.1.val : Matrix _ _ ℂ) (p.1, p.2.2) (q.1, h ▸ q.2.2)
      else 0 := by
  rfl

/-- `varSymReflection` is Hermitian. -/
theorem varSymReflection_conjTranspose (α : Type*) [Fintype α] [DecidableEq α] (N : ℕ) :
    ((varSymReflection α N).val)ᴴ = (varSymReflection α N).val := by
  ext p q
  simp only [Matrix.conjTranspose_apply, varSymReflection_apply]
  by_cases h : p.2.1 = q.2.1
  · rcases p with ⟨pa, ⟨pk, pu⟩⟩
    rcases q with ⟨qa, ⟨qk, qu⟩⟩
    dsimp only at h ⊢
    subst h
    simp only [↓reduceDIte]
    have hh := congrFun (congrFun (symReflection_conjTranspose α pk.val) (pa, pu)) (qa, qu)
    simpa [Matrix.conjTranspose_apply] using hh
  · have h' : q.2.1 ≠ p.2.1 := fun he => h he.symm
    simp [h, h']

/-- `varSymReflection` is involutive. -/
theorem varSymReflection_mul_self (α : Type*) [Fintype α] [DecidableEq α] (N : ℕ) :
    (varSymReflection α N).val * (varSymReflection α N).val = 1 := by
  have hu := mem_unitaryGroup_iff.mp (varSymReflection α N).2
  rwa [Matrix.star_eq_conjTranspose, varSymReflection_conjTranspose] at hu

/-- `varSymReflection` is count-block-diagonal (`R p q ≠ 0 → p.2.1 = q.2.1`). -/
theorem varSymReflection_counts_eq {α : Type*} [Fintype α] [DecidableEq α] (N : ℕ)
    (p q : α × VarCopies α N) (h : (varSymReflection α N : Matrix _ _ ℂ) p q ≠ 0) :
    p.2.1 = q.2.1 := by
  rw [varSymReflection_apply] at h
  by_contra hne
  exact h (by simp [hne])

/-- **Single-query variable-copy symmetric-subspace bound**: if a state `state` on `(α × VarCopies
α N) × W`
is supported only on sectors `k ≥ k₀` where the copy register holds `tensorPower ψ k`, then
`‖(R₀ - R₁) state‖ ≤ (2 / √(k₀ + 1)) * ‖state‖`. -/
theorem norm_varVecReflection_sub_varSymReflection_le {α W : Type*} [Fintype α] [DecidableEq α]
    [Fintype W] [DecidableEq W] {ψ : EuclideanSpace ℂ α} (hψ : ‖ψ‖ = 1) (N k₀ : ℕ)
    (state : EuclideanSpace ℂ ((α × VarCopies α N) × W))
    (hsupp : ∀ k : Fin N, ∃ Φk : EuclideanSpace ℂ (α × W),
      (k.val < k₀ → Φk = 0) ∧
      ∀ a u w, state.ofLp ((a, ⟨k, u⟩), w) = Φk.ofLp (a, w) * (tensorPower ψ k.val).ofLp u) :
    let R₀ : Matrix ((α × VarCopies α N) × W) ((α × VarCopies α N) × W) ℂ :=
      ((vecReflection ψ hψ : Matrix α α ℂ) ⊗ₖ (1 : Matrix (VarCopies α N) _ ℂ)) ⊗ₖ
        (1 : Matrix W W ℂ)
    let R₁ : Matrix ((α × VarCopies α N) × W) ((α × VarCopies α N) × W) ℂ :=
      (varSymReflection α N : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix W W ℂ)
    ‖WithLp.toLp 2 ((R₀ - R₁) *ᵥ state.ofLp)‖ ≤
      2 / Real.sqrt ((k₀ : ℝ) + 1) * ‖state‖ := by
  intro R₀ R₁
 -- By sector orthogonality, split the squared norm across `k: Fin N`.
 -- Each sector `k ≥ k₀` contributes at most `4 / (k + 1) * ‖Φk‖² ≤ 4 / (k₀ + 1) * ‖Φk‖²`.
 -- Sectors `k < k₀` have `Φk = 0` and contribute `0`.
  have hsq : ‖WithLp.toLp 2 ((R₀ - R₁) *ᵥ state.ofLp)‖ ^ 2 ≤
      4 / ((k₀ : ℝ) + 1) * ‖state‖ ^ 2 := by
    choose Φ hΦzero hΦeq using hsupp
    let e : ((α × VarCopies α N) × W) ≃ Σ k : Fin N, (α × (Fin k.val → α)) × W :=
      { toFun := fun p => ⟨p.1.2.1, ((p.1.1, p.1.2.2), p.2)⟩
        invFun := fun q => ((q.2.1.1, ⟨q.1, q.2.1.2⟩), q.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hnorm_state : ‖state‖ ^ 2 = ∑ k : Fin N, ‖Φ k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp, Fintype.sum_sigma]
      refine sum_congr rfl fun k _ => ?_
      simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
      simp_rw [hΦeq k, norm_mul, mul_pow]
      have h1 : ∀ a : α, ∀ u : Fin k.val → α,
          (∑ w : W, ‖(Φ k).ofLp (a, w)‖ ^ 2 * ‖(tensorPower ψ k.val).ofLp u‖ ^ 2) =
          (∑ w : W, ‖(Φ k).ofLp (a, w)‖ ^ 2) * ‖(tensorPower ψ k.val).ofLp u‖ ^ 2 := fun _ _ => by
        rw [Finset.sum_mul]
      simp_rw [h1, ← Finset.mul_sum]
      have hψsq : (∑ u : Fin k.val → α, ‖(tensorPower ψ k.val).ofLp u‖ ^ 2) = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, norm_tensorPower, hψ, one_pow, one_pow]
      have hΦsq : (∑ a : α, ∑ w : W, ‖(Φ k).ofLp (a, w)‖ ^ 2) = ‖Φ k‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [← Finset.sum_mul, hΦsq, hψsq, mul_one]
    rw [EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp, Fintype.sum_sigma, hnorm_state,
      Finset.mul_sum]
    refine sum_le_sum fun k _ => ?_
 -- Sector `k`: `((R₀ - R₁) *ᵥ state)` in sector `k` equals
 -- sector-`k` `(R₀_k - R₁_k) *ᵥ (Φ k ⊗ ψ^{⊗ k})`.
    let R₀k : Matrix ((α × (Fin k.val → α)) × W) ((α × (Fin k.val → α)) × W) ℂ :=
      ((vecReflection ψ hψ : Matrix α α ℂ) ⊗ₖ (1 : Matrix (Fin k.val → α) _ ℂ)) ⊗ₖ
        (1 : Matrix W W ℂ)
    let R₁k : Matrix ((α × (Fin k.val → α)) × W) ((α × (Fin k.val → α)) × W) ℂ :=
      (symReflection α k.val : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix W W ℂ)
    let st_k : EuclideanSpace ℂ ((α × (Fin k.val → α)) × W) :=
      WithLp.toLp 2 fun q => (Φ k).ofLp (q.1.1, q.2) * (tensorPower ψ k.val).ofLp q.1.2
    have hsec : ∀ q : (α × (Fin k.val → α)) × W,
        ((R₀ - R₁) *ᵥ state.ofLp) (e.symm ⟨k, q⟩) = ((R₀k - R₁k) *ᵥ st_k.ofLp) q := by
      intro q
      rw [sub_mulVec, sub_mulVec]
      simp only [R₀, R₁, R₀k, R₁k, Pi.sub_apply, mulVec, dotProduct, kroneckerMap_apply,
        Matrix.one_apply, e, Equiv.coe_fn_symm_mk]
      congr 1
      · rw [← e.symm.sum_comp, Fintype.sum_sigma]
        simp only [e, Equiv.coe_fn_symm_mk]
        rw [sum_eq_single k]
        · refine sum_congr rfl fun r _ => ?_
          simp [st_k, hΦeq k]
        · intro k' _ hk'
          refine sum_eq_zero fun r _ => ?_
          have hne : (⟨k, q.1.2⟩ : VarCopies α N) ≠ ⟨k', r.1.2⟩ := fun h =>
            hk' (congrArg Sigma.fst h).symm
          simp [hne]
        · intro h; exact absurd (mem_univ _) h
      · rw [← e.symm.sum_comp, Fintype.sum_sigma]
        simp only [e, Equiv.coe_fn_symm_mk]
        rw [sum_eq_single k]
        · refine sum_congr rfl fun r _ => ?_
          simp [varSymReflection, st_k, hΦeq k]
        · intro k' _ hk'
          refine sum_eq_zero fun r _ => ?_
          simp [varSymReflection, Ne.symm hk']
        · intro h; exact absurd (mem_univ _) h
    have hsum_k : (∑ q : (α × (Fin k.val → α)) × W,
        ‖((R₀ - R₁) *ᵥ state.ofLp) (e.symm ⟨k, q⟩)‖ ^ 2) =
        ‖WithLp.toLp 2 ((R₀k - R₁k) *ᵥ st_k.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact sum_congr rfl fun q _ => by rw [hsec q]
    rw [hsum_k]
    by_cases hk : k.val < k₀
    · have hz : Φ k = 0 := hΦzero k hk
      have hst0 : st_k = 0 := by ext q; simp [st_k, hz]
      rw [hst0]
      simp only [WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero, norm_zero, zero_pow two_ne_zero]
      positivity
    · have hkge : k₀ ≤ k.val := Nat.le_of_not_lt hk
      have hbound := norm_vecReflection_sub_symReflection_le hψ k.val (Φ k)
      have hsq_k := pow_le_pow_left₀ (norm_nonneg _) hbound 2
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq_k
      refine hsq_k.trans ?_
      have hinv : 4 / ((k.val : ℝ) + 1) ≤ 4 / ((k₀ : ℝ) + 1) := by
        gcongr
      exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
  have hsqrt := Real.le_sqrt_of_sq_le hsq
  have h4 : Real.sqrt (4 / ((k₀ : ℝ) + 1) * ‖state‖ ^ 2) =
      2 / Real.sqrt ((k₀ : ℝ) + 1) * ‖state‖ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_sq (norm_nonneg _)]
  rwa [h4] at hsqrt

/-- **Corollary **: variable-copy symmetric-subspace hybrid bound.
If `Q` queries are answered by `P_|ψ⟩` vs `Sym^{*+1}` while copies of `|ψ⟩` may be added or
removed between queries (with at least `ℓ - T` copies remaining before every query), the final
joint states have trace distance at most `2 Q / √(ℓ - T + 1)`. -/
theorem varSymReflection_traceDistance_le {α W : Type*} [Fintype α] [DecidableEq α]
    [Fintype W] [DecidableEq W] {ψ : EuclideanSpace ℂ α} (hψ : ‖ψ‖ = 1) (N ℓ T Q : ℕ)
    (_hT : T ≤ ℓ)
    (U : ℕ → EuclideanSpace ℂ ((α × VarCopies α N) × W) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((α × VarCopies α N) × W))
    (init : EuclideanSpace ℂ ((α × VarCopies α N) × W)) (hinit : ‖init‖ = 1)
    (hinv : ∀ j : ℕ, j < Q →
      let R₀ : EuclideanSpace ℂ ((α × VarCopies α N) × W) →ₗᵢ[ℂ] _ :=
        (unitaryEquiv ⟨((vecReflection ψ hψ : Matrix α α ℂ) ⊗ₖ
          (1 : Matrix (VarCopies α N) _ ℂ)) ⊗ₖ (1 : Matrix W W ℂ),
          kronecker_mem_unitary (kronecker_mem_unitary (vecReflection ψ hψ).2 (one_mem _))
            (one_mem _)⟩).toLinearIsometry
      let st : EuclideanSpace ℂ ((α × VarCopies α N) × W) :=
        Nat.rec (U 0 init) (fun i s => U (i + 1) (R₀ s)) j
      ∀ k : Fin N, ∃ Φk : EuclideanSpace ℂ (α × W),
        (k.val < ℓ - T → Φk = 0) ∧
        ∀ a u w, st.ofLp ((a, ⟨k, u⟩), w) = Φk.ofLp (a, w) * (tensorPower ψ k.val).ofLp u) :
    let R₀ : EuclideanSpace ℂ ((α × VarCopies α N) × W) →ₗᵢ[ℂ] _ :=
      (unitaryEquiv ⟨((vecReflection ψ hψ : Matrix α α ℂ) ⊗ₖ
        (1 : Matrix (VarCopies α N) _ ℂ)) ⊗ₖ (1 : Matrix W W ℂ),
        kronecker_mem_unitary (kronecker_mem_unitary (vecReflection ψ hψ).2 (one_mem _))
          (one_mem _)⟩).toLinearIsometry
    let R₁ : EuclideanSpace ℂ ((α × VarCopies α N) × W) →ₗᵢ[ℂ] _ :=
      (unitaryEquiv ⟨(varSymReflection α N : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix W W ℂ),
        kronecker_mem_unitary (varSymReflection α N).2 (one_mem _)⟩).toLinearIsometry
    let run : (EuclideanSpace ℂ ((α × VarCopies α N) × W) →ₗᵢ[ℂ] _) → ℕ → _ :=
      fun O k => Nat.rec (U 0 init) (fun j s => U (j + 1) (O s)) k
    traceDistance (pureState (run R₀ Q)) (pureState (run R₁ Q)) ≤
      2 * (Q : ℝ) / Real.sqrt (((ℓ - T : ℕ) : ℝ) + 1) := by
  intro R₀ R₁ run
  have hnorm : ∀ O : EuclideanSpace ℂ ((α × VarCopies α N) × W) →ₗᵢ[ℂ] _, ∀ k,
      ‖run O k‖ = 1 := fun O k => by
    induction k with
    | zero => simpa [run] using ((U 0).norm_map init).trans hinit
    | succ k ih =>
      change ‖U (k + 1) (O (run O k))‖ = 1
      rw [LinearIsometryEquiv.norm_map, O.norm_map, ih]
  have hbound : ∀ k : ℕ, k ≤ Q →
      ‖run R₀ k - run R₁ k‖ ≤ 2 * (k : ℝ) / Real.sqrt (((ℓ - T : ℕ) : ℝ) + 1) := by
    intro k hk
    induction k with
    | zero => simp [run]
    | succ k ih =>
      have hrw : run R₀ (k + 1) - run R₁ (k + 1) = U (k + 1) (R₀ (run R₀ k) - R₁ (run R₁ k)) := by
        change U (k + 1) (R₀ (run R₀ k)) - U (k + 1) (R₁ (run R₁ k)) = _
        rw [map_sub]
      rw [hrw, LinearIsometryEquiv.norm_map]
      have hstep := norm_varVecReflection_sub_varSymReflection_le hψ N (ℓ - T) (run R₀ k)
        (hinv k (Nat.lt_of_succ_le hk))
      rw [hnorm R₀ k, mul_one] at hstep
      have hdiff_eq : R₀ (run R₀ k) - R₁ (run R₀ k) =
          WithLp.toLp 2 ((((vecReflection ψ hψ : Matrix α α ℂ) ⊗ₖ
            (1 : Matrix (VarCopies α N) _ ℂ)) ⊗ₖ (1 : Matrix W W ℂ) -
            ((varSymReflection α N : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix W W ℂ))) *ᵥ
            (run R₀ k).ofLp) := by
        ext p
        simp only [R₀, R₁, LinearIsometryEquiv.coe_toLinearIsometry, unitaryEquiv_apply,
          PiLp.sub_apply, sub_mulVec, Pi.sub_apply]
      have hdiff : ‖R₀ (run R₀ k) - R₁ (run R₀ k)‖ ≤
          2 / Real.sqrt (((ℓ - T : ℕ) : ℝ) + 1) := by
        rw [hdiff_eq]
        exact hstep
      have hih := ih (Nat.le_of_succ_le hk)
      calc ‖R₀ (run R₀ k) - R₁ (run R₁ k)‖
          ≤ ‖R₀ (run R₀ k) - R₁ (run R₀ k)‖ + ‖R₁ (run R₀ k) - R₁ (run R₁ k)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖R₀ (run R₀ k) - R₁ (run R₀ k)‖ + ‖run R₀ k - run R₁ k‖ := by
            rw [← map_sub, R₁.norm_map]
        _ ≤ 2 / Real.sqrt (((ℓ - T : ℕ) : ℝ) + 1) +
            2 * (k : ℝ) / Real.sqrt (((ℓ - T : ℕ) : ℝ) + 1) := by linarith
        _ = 2 * ((k + 1 : ℕ) : ℝ) / Real.sqrt (((ℓ - T : ℕ) : ℝ) + 1) := by push_cast; ring
  exact (traceDistance_pureState_le_norm_sub (hnorm R₀ Q) (hnorm R₁ Q)).trans (hbound Q le_rfl)

end CslibFrontier.Quantum.SymmetricSubspace
