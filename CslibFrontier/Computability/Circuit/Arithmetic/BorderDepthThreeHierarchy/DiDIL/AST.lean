/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDepthThreeHierarchy.DiagClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-valuation carriers and rational logarithmic-derivative AST compilation

This module provides the polynomial-valuation and AST compilation infrastructure for constructive
divide-and-derive inductive linearization of border depth-three circuits:

* `YZPoly`, `liftYZ`, `evalEps0`, and `evalEps0_liftYZ_commutes`: the bi-parameter polynomial ring
  `(F[ε][z])[y_0, ..., y_{r-1}]` together with its `ε = 0` specialization and derivation laws.
* `ModZPow` and `modZPow_rules`: congruence modulo `z^K` and its ring and differential stability.
* `yzEpsOrder`, `yzStripEps`, `yzEpsOrder_spec`, `mvZOrder`, and `mvZOrder_spec`: global
  `ε`-valuation stripping and `z`-valuation extraction.
* `extractZCoeff_border_from_modZPow`: triangular extraction of leading `z`- and `ε`-coefficients
  from a modulo-`z^K` diagonal circuit approximation into `HasBorderDiag`.
* `DerivDir`, `applyDerivDir`, `YZGate`, `DLogRatAST`, `evalExactAST`,
  `dlogProd_leaf_compile_spec`, and `dlogRatAST_compile_spec`: compilation of rational expressions
  built from `ε`-scalars, logarithmic derivatives of factor products, ring operations, and
  quotient derivatives into diagonal circuits modulo `z^{N - derivDepth}`.
* `mv_pderiv_quotient_zero_imp_const_mul`: characteristic-zero criterion showing that two nonzero
  multivariate polynomials with identically vanishing quotient partial derivatives are constant
  scalar multiples of one another.

## Main definitions

* `Cslib.Circuits.Arithmetic.BorderDepthThree.YZPoly`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.ModZPow`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.yzEpsOrder`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.mvZOrder`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.DerivDir`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.YZGate`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.DLogRatAST`

## Main results

* `Cslib.Circuits.Arithmetic.BorderDepthThree.extractZCoeff_border_from_modZPow`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.dlogProd_leaf_compile_spec`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.dlogRatAST_compile_spec`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.mv_pderiv_quotient_zero_imp_const_mul`
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.BorderDepthThree

/-! ## 1. Bi-Parameter Carrier `(F[ε][z])[y]`, Congruence `ModZPow`, and Valuations -/

/-- Unified polynomial carrier `(F[ε][z])[y_0, ..., y_{r-1}]`:
outer `Polynomial` is `z`, inner `Polynomial F` is `ε`, and `MvPolynomial (Fin r)` is `y`. -/
abbrev YZPoly (F : Type*) [CommSemiring F] (r : ℕ) :=
  MvPolynomial (Fin r) (Polynomial (Polynomial F))

/-- Embed an `ε`-free polynomial `P ∈ (F[z])[y]` into `YZPoly F r = (F[ε][z])[y]`. -/
noncomputable def liftYZ {F : Type*} [CommSemiring F] {r : ℕ} :
    MvPolynomial (Fin r) (Polynomial F) →+* YZPoly F r :=
  MvPolynomial.map (Polynomial.mapRingHom Polynomial.C)

/-- Set `ε = 0` (`Polynomial.constantCoeff`) on `YZPoly F r`, projecting
`(F[ε][z])[y] →+* (F[z])[y]`. -/
noncomputable def evalEps0 {F : Type*} [CommSemiring F] {r : ℕ} :
    YZPoly F r →+* MvPolynomial (Fin r) (Polynomial F) :=
  MvPolynomial.map (Polynomial.mapRingHom Polynomial.constantCoeff)

/-- Exact retraction and derivative commutation laws for `liftYZ` and `evalEps0`. -/
theorem evalEps0_liftYZ_commutes {F : Type*} [CommRing F] {r : ℕ} :
    (∀ P : MvPolynomial (Fin r) (Polynomial F), evalEps0 (liftYZ P) = P) ∧
    (∀ (u : ℕ) (P : YZPoly F r), epsCoeff 0 (epsCoeff u P) = epsCoeff u (evalEps0 P)) ∧
    (∀ (v : Fin r) (P : YZPoly F r),
      evalEps0 (MvPolynomial.pderiv v P) = MvPolynomial.pderiv v (evalEps0 P)) ∧
    (∀ P : YZPoly F r, evalEps0 (derivZPoly P) = derivZPoly (evalEps0 P)) ∧
    (∀ (v : Fin r) (P : MvPolynomial (Fin r) (Polynomial F)),
      MvPolynomial.pderiv v (liftYZ P) = liftYZ (MvPolynomial.pderiv v P)) ∧
    (∀ P : MvPolynomial (Fin r) (Polynomial F),
      derivZPoly (liftYZ P) = liftYZ (derivZPoly P)) := by
  have hcomp_id : (Polynomial.mapRingHom (Polynomial.constantCoeff (R := F))).comp
      (Polynomial.mapRingHom Polynomial.C) = RingHom.id (Polynomial F) := by
    ext n <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P
    unfold evalEps0 liftYZ
    rw [MvPolynomial.map_map, hcomp_id, MvPolynomial.map_id]
  · intro u P
    ext1 α
    simp [coeff_epsCoeff, evalEps0, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom,
      Polynomial.coeff_map, Polynomial.constantCoeff_apply]
  · intro v P
    unfold evalEps0
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q ihp ihq => rw [map_add, map_add, ihp, ihq, map_add, map_add]
    | mul_X p w ihp =>
      rw [map_mul (MvPolynomial.map _), MvPolynomial.map_X, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.map_X, ihp, MvPolynomial.pderiv_X]
      by_cases hwv : w = v
      · subst hwv; simp
      · simp [Pi.single_eq_of_ne hwv]
  · intro P
    ext1 α
    rw [evalEps0, MvPolynomial.coeff_map, (derivZPoly_rules (R := Polynomial F) (n := r)).1,
      (derivZPoly_rules (R := F) (n := r)).1, MvPolynomial.coeff_map]
    exact (Polynomial.derivative_map _ _).symm
  · intro v P
    unfold liftYZ
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q ihp ihq => rw [map_add, map_add, ihp, ihq, map_add, map_add]
    | mul_X p w ihp =>
      rw [map_mul (MvPolynomial.map _), MvPolynomial.map_X, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.map_X, ihp, MvPolynomial.pderiv_X]
      by_cases hwv : w = v
      · subst hwv; simp
      · simp [Pi.single_eq_of_ne hwv]
  · intro P
    ext1 α
    rw [liftYZ, MvPolynomial.coeff_map, (derivZPoly_rules (R := Polynomial F) (n := r)).1,
      (derivZPoly_rules (R := F) (n := r)).1, MvPolynomial.coeff_map]
    exact Polynomial.derivative_map _ _

/-- Congruence modulo `z^K` in `YZPoly F r`:
for every `y`-monomial `α` and every `z`-exponent `u < K`,
`(P.coeff α).coeff u = (Q.coeff α).coeff u`. -/
def ModZPow {F : Type*} [CommSemiring F] {r : ℕ} (K : ℕ) (P Q : YZPoly F r) : Prop :=
  ∀ (α : Fin r →₀ ℕ) (u : ℕ), u < K →
    (P.coeff α).coeff u = (Q.coeff α).coeff u

/-- Ring and differential congruence rules for `ModZPow K`. -/
theorem modZPow_rules {F : Type*} [CommRing F] {r : ℕ} :
    (∀ (K : ℕ) (P : YZPoly F r), ModZPow K P P) ∧
    (∀ {K : ℕ} {P Q : YZPoly F r}, ModZPow K P Q → ModZPow K Q P) ∧
    (∀ {K : ℕ} {P Q R : YZPoly F r}, ModZPow K P Q → ModZPow K Q R → ModZPow K P R) ∧
    (∀ {K₁ K₂ : ℕ} {P Q : YZPoly F r}, K₁ ≤ K₂ → ModZPow K₂ P Q → ModZPow K₁ P Q) ∧
    (∀ {K : ℕ} {P₁ P₂ Q₁ Q₂ : YZPoly F r},
      ModZPow K P₁ P₂ → ModZPow K Q₁ Q₂ →
      ModZPow K (P₁ + Q₁) (P₂ + Q₂) ∧
      ModZPow K (P₁ - Q₁) (P₂ - Q₂) ∧
      ModZPow K (P₁ * Q₁) (P₂ * Q₂)) ∧
    (∀ {K : ℕ} (v : Fin r) {P Q : YZPoly F r},
      ModZPow K P Q → ModZPow K (MvPolynomial.pderiv v P) (MvPolynomial.pderiv v Q)) ∧
    (∀ {K : ℕ} {P Q : YZPoly F r},
      ModZPow (K + 1) P Q → ModZPow K (derivZPoly P) (derivZPoly Q)) := by
  refine ⟨fun _ _ _ _ _ => rfl,
    fun h α u hu => (h α u hu).symm,
    fun h1 h2 α u hu => (h1 α u hu).trans (h2 α u hu),
    fun hle h α u hu => h α u (lt_of_lt_of_le hu hle), ?_, ?_, ?_⟩
  · intro K P₁ P₂ Q₁ Q₂ hP hQ
    refine ⟨fun α u hu => ?_, fun α u hu => ?_, fun α u hu => ?_⟩
    · simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP α u hu, hQ α u hu]
    · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, Polynomial.coeff_sub,
        Polynomial.coeff_sub, hP α u hu, hQ α u hu]
    · classical
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul,
        Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq_eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      rw [hP p.1 q.1 (by omega), hQ p.2 q.2 (by omega)]
  · intro K v P Q h α u hu
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
      ← Nat.cast_add_one, ← Polynomial.C_eq_natCast,
      Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, h _ u hu]
  · intro K P Q h α u hu
    rw [(derivZPoly_rules (R := Polynomial F) (n := r)).1,
      (derivZPoly_rules (R := Polynomial F) (n := r)).1,
      Polynomial.coeff_derivative, Polynomial.coeff_derivative, h α (u + 1) (by omega)]

open scoped Classical in
/-- Global minimum `ε`-order across all `(y, z)`-monomials of `P : YZPoly F r`. -/
noncomputable def yzEpsOrder {F : Type*} [CommSemiring F] {r : ℕ} (P : YZPoly F r) : ℕ :=
  let S_all : Finset ℕ :=
    P.support.biUnion fun α =>
      ((P.coeff α).support.filter fun u =>
        (P.coeff α).coeff u ≠ 0).image fun u =>
          epsOrder ((P.coeff α).coeff u)
  if h : S_all.Nonempty then S_all.min' h else 0

/-- Divide every `(y, z)`-coefficient of `P : YZPoly F r` down by `ε^a`. -/
noncomputable def yzStripEps {F : Type*} [CommSemiring F] {r : ℕ}
    (a : ℕ) (P : YZPoly F r) : YZPoly F r :=
  ∑ α ∈ P.support,
    MvPolynomial.monomial α
      (∑ u ∈ (P.coeff α).support,
        Polynomial.monomial u (polyShiftDown a ((P.coeff α).coeff u)))

/-- Exact specification of `yzEpsOrder` and `yzStripEps`:
every nonzero `P : YZPoly F r` decomposes as `P = ε^(yzEpsOrder P) * yzStripEps (yzEpsOrder P) P`
with `evalEps0 (yzStripEps (yzEpsOrder P) P) ≠ 0`. -/
theorem yzEpsOrder_spec {F : Type*} [CommRing F] {r : ℕ} {P : YZPoly F r} (hP : P ≠ 0) :
    let a := yzEpsOrder P
    (∀ (α : Fin r →₀ ℕ) (u c : ℕ), c < a → (((P.coeff α).coeff u).coeff c) = 0) ∧
    P = MvPolynomial.C (Polynomial.C (Polynomial.X ^ a : Polynomial F)) * yzStripEps a P ∧
    evalEps0 (yzStripEps a P) ≠ 0 := by
  classical
  let S_all : Finset ℕ :=
    P.support.biUnion fun α =>
      ((P.coeff α).support.filter fun u =>
        (P.coeff α).coeff u ≠ 0).image fun u =>
          epsOrder ((P.coeff α).coeff u)
  have hNe : S_all.Nonempty := by
    obtain ⟨α, hα⟩ : P.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; apply hP; ext1 β
      by_contra hc
      have hmem : β ∈ P.support := MvPolynomial.mem_support_iff.mpr (by simpa using hc)
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    have hp_ne : P.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
    obtain ⟨u, hu⟩ : (P.coeff α).support.Nonempty :=
      Polynomial.support_nonempty.mpr hp_ne
    have hu_ne : (P.coeff α).coeff u ≠ 0 := Polynomial.mem_support_iff.mp hu
    refine ⟨epsOrder ((P.coeff α).coeff u), Finset.mem_biUnion.mpr ⟨α, hα, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hu_ne⟩, rfl⟩
  have ha_def : yzEpsOrder P = S_all.min' hNe := by
    unfold yzEpsOrder; exact dite_eq_left hNe
  dsimp only
  generalize ha_gen : yzEpsOrder P = a
  rw [ha_gen] at ha_def
  have hvan : ∀ (α : Fin r →₀ ℕ) (u c : ℕ),
      c < a → (((P.coeff α).coeff u).coeff c) = 0 := by
    intro α u c hc
    by_cases hcu : (P.coeff α).coeff u = 0
    · rw [hcu, Polynomial.coeff_zero]
    · have hp_ne : P.coeff α ≠ 0 := fun h0 => hcu (by rw [h0, Polynomial.coeff_zero])
      have hmem : epsOrder ((P.coeff α).coeff u) ∈ S_all := by
        refine Finset.mem_biUnion.mpr ⟨α, MvPolynomial.mem_support_iff.mpr hp_ne, ?_⟩
        exact Finset.mem_image.mpr
          ⟨u, Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hcu, hcu⟩, rfl⟩
      have ha_le : a ≤ epsOrder ((P.coeff α).coeff u) := by
        rw [ha_def]; exact Finset.min'_le S_all _ hmem
      have hspec := (epsOrder_spec hcu).1
      have hce := congrArg (fun q => q.coeff c) hspec
      rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)] at hce
      exact hce
  have hcoeff_strip : ∀ (α : Fin r →₀ ℕ) (u : ℕ),
      ((yzStripEps a P).coeff α).coeff u =
        polyShiftDown a ((P.coeff α).coeff u) := by
    intro α u
    unfold yzStripEps
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hα : α ∈ P.support
    · rw [Finset.sum_eq_single α]
      · simp only [↓reduceIte, Polynomial.finsetSum_coeff]
        by_cases hu : u ∈ (P.coeff α).support
        · rw [Finset.sum_eq_single u]
          · exact Polynomial.coeff_monomial_same _ _
          · intro w _ hne; exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hne)
          · intro hnot; exact absurd hu hnot
        · rw [Finset.sum_eq_zero]
          · rw [Polynomial.notMem_support_iff.mp hu]; simp [polyShiftDown]
          · intro w hw
            exact Polynomial.coeff_monomial_of_ne _ (fun h : u = w => hu (h ▸ hw))
      · intro β _ hne; exact ite_eq_right hne
      · intro hnot; exact absurd hα hnot
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hα]; simp [polyShiftDown]
      · intro β hβ; exact ite_eq_right (fun h : β = α => hα (h ▸ hβ))
  refine ⟨hvan, ?_, ?_⟩
  · ext α u c
    rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, hcoeff_strip,
      Polynomial.coeff_X_pow_mul']
    by_cases hle : a ≤ c
    · rw [ite_eq_left hle, coeff_polyShiftDown, Nat.add_sub_of_le hle]
    · rw [ite_eq_right hle]; exact hvan α u c (by omega)
  · have hmem : a ∈ S_all := by rw [ha_def]; exact Finset.min'_mem S_all hNe
    rcases Finset.mem_biUnion.mp hmem with ⟨α, _, hmem_u⟩
    rcases Finset.mem_image.mp hmem_u with ⟨u, huf, ha_eq⟩
    have hcu : (P.coeff α).coeff u ≠ 0 := (Finset.mem_filter.mp huf).2
    intro h0
    have hc0 : ((evalEps0 (yzStripEps a P)).coeff α).coeff u = 0 := by
      rw [h0]; simp
    simp only [evalEps0, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
      Polynomial.constantCoeff_apply, hcoeff_strip, coeff_polyShiftDown, Nat.add_zero] at hc0
    rw [← ha_eq] at hc0
    have hspec := epsOrder_spec hcu
    have hce := congrArg (fun q => q.coeff (epsOrder ((P.coeff α).coeff u))) hspec.1
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at hce
    exact hspec.2 (hce.symm.trans hc0)

open scoped Classical in
/-- Minimum `z`-valuation `mvZOrder p` of an `ε`-free polynomial
`p : MvPolynomial (Fin r) (Polynomial F)`. -/
noncomputable def mvZOrder {F : Type*} [CommSemiring F] {r : ℕ}
    (p : MvPolynomial (Fin r) (Polynomial F)) : ℕ :=
  let S_z := (p.support.filter fun α => p.coeff α ≠ 0).image
    fun α => epsOrder (p.coeff α)
  if h : S_z.Nonempty then S_z.min' h else 0

/-- Specification of `mvZOrder`: `epsCoeff u p = 0` for `u < mvZOrder p`,
`epsCoeff (mvZOrder p) p ≠ 0`, and `mvZOrder p ≤ D_z` whenever every `p.coeff α` has
`natDegree ≤ D_z`. -/
theorem mvZOrder_spec {F : Type*} [CommRing F] {r : ℕ}
    {p : MvPolynomial (Fin r) (Polynomial F)} (hp : p ≠ 0) :
    let u₀ := mvZOrder p
    (∀ u < u₀, epsCoeff u p = 0) ∧
    epsCoeff u₀ p ≠ 0 ∧
    (∀ D_z : ℕ, (∀ α, (p.coeff α).natDegree ≤ D_z) → u₀ ≤ D_z) := by
  have hspec := mvPolyEpsOrder_spec hp
  have heq_ord : mvZOrder p = mvPolyEpsOrder p := rfl
  rw [← heq_ord] at hspec
  refine ⟨hspec.1, hspec.2.1, fun D_z hDeg => ?_⟩
  by_contra hgt
  apply hspec.2.1
  ext1 α
  rw [coeff_epsCoeff]
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hDeg α) (Nat.lt_of_not_le hgt))

/-! ## 2. Triangular `z^u` and `ε^a` Extraction from `ModZPow` Approximations -/

/-- **Triangular `z^u` and `ε^a` Extraction**:
Suppose `P_circ : DiagCircuit (Polynomial (Polynomial F)) r sP` (`maxExp ≤ E`, `HasZDegBound C_z 2`)
satisfies `ModZPow K (L_e * P_circ.evalPoly) (C (C A_e) * P)` where `P ≠ 0`,
`epsCoeff 0 L_e = MvPolynomial.C c_L` (`c_L.coeff 0 ≠ 0`), and `A_e.coeff 0 ≠ 0`.
Let `p₀ := evalEps0 (yzStripEps (yzEpsOrder P) P) ≠ 0` and `u_P := mvZOrder p₀`.
Whenever `u_P < K` and `C_z + E * 2 ≤ N_z`, the leading `z^{u_P}`-coefficient `epsCoeff u_P p₀`
is nonzero and belongs to `HasBorderDiag F r ((N_z + 1) * sP) E`. -/
theorem extractZCoeff_border_from_modZPow {F : Type*} [Field F] [CharZero F]
    {r sP E C_z N_z K : ℕ}
    (P_circ : DiagCircuit (Polynomial (Polynomial F)) r sP)
    (hExp : P_circ.maxExp ≤ E) (hZ : P_circ.HasZDegBound C_z 2) (hN_z : C_z + E * 2 ≤ N_z)
    {P L_e : YZPoly F r} (hP : P ≠ 0) {c_L A_e : Polynomial F}
    (hcL0 : c_L.coeff 0 ≠ 0) (hAe0 : A_e.coeff 0 ≠ 0)
    (hL0 : epsCoeff 0 L_e = MvPolynomial.C c_L)
    (hMod : ModZPow K (L_e * P_circ.evalPoly) (MvPolynomial.C (Polynomial.C A_e) * P))
    (hu_lt : mvZOrder (evalEps0 (yzStripEps (yzEpsOrder P) P)) < K) :
    let p₀ := evalEps0 (yzStripEps (yzEpsOrder P) P)
    let u_P := mvZOrder p₀
    epsCoeff u_P p₀ ≠ 0 ∧
    HasBorderDiag F r ((N_z + 1) * sP) E (epsCoeff u_P p₀) := by
  rcases yzEpsOrder_spec hP with ⟨hP_van, hP_eq, hp₀_ne⟩
  let a_P := yzEpsOrder P
  let p₀ := evalEps0 (yzStripEps a_P P)
  let u_P := mvZOrder p₀
  rcases mvZOrder_spec hp₀_ne with ⟨hu_van, hu_ne, _⟩
  refine ⟨hu_ne, ?_⟩
  have hZConv : ∀ u < K,
      (∑ w ∈ Finset.range (u + 1),
        epsCoeff w L_e * epsCoeff (u - w) P_circ.evalPoly) =
      MvPolynomial.C A_e * epsCoeff u P := by
    intro u hu
    classical
    ext1 α
    have hm := hMod α u hu
    rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hm
    rw [MvPolynomial.coeff_C_mul, coeff_epsCoeff, ← hm, MvPolynomial.coeff_mul,
      Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_comm, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [coeff_epsCoeff, coeff_epsCoeff]
  have hCancelCL : ∀ (Z : MvPolynomial (Fin r) (Polynomial F)) (B : ℕ),
      (∀ c ≤ B, epsCoeff c (MvPolynomial.C c_L * Z) = 0) →
      ∀ c ≤ B, epsCoeff c Z = 0 := by
    intro Z B hBZ c
    induction c using Nat.strong_induction_on with
    | ind c ihc =>
      intro hcB
      ext1 α
      rw [coeff_epsCoeff]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have hzero := congrArg (fun q : MvPolynomial (Fin r) F => q.coeff α) (hBZ c hcB)
      rw [coeff_epsCoeff, MvPolynomial.coeff_C_mul,
        Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos c))] at hzero
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hzero
      have herase : (∑ m ∈ (Finset.range (c + 1)).erase 0,
          c_L.coeff m * (Z.coeff α).coeff (c - m)) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rcases Finset.mem_erase.mp hm with ⟨hm0, hmr⟩
        have hlt : c - m < c := by have := Finset.mem_range.mp hmr; omega
        have hz := congrArg (fun q : MvPolynomial (Fin r) F => q.coeff α)
          (ihc (c - m) hlt (by omega))
        rw [coeff_epsCoeff] at hz
        simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hz
        rw [hz, mul_zero]
      rw [herase, add_zero, Nat.sub_zero] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left hcL0
  have hMulVan : ∀ (U Z : MvPolynomial (Fin r) (Polynomial F)) (B : ℕ),
      (∀ c ≤ B, epsCoeff c Z = 0) → ∀ c ≤ B, epsCoeff c (U * Z) = 0 := by
    intro U Z B hZ c hcB
    classical
    ext1 α
    rw [coeff_epsCoeff, MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq_le : q.2 ≤ B := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq; omega
    have hz := congrArg (fun r_p : MvPolynomial (Fin r) F => r_p.coeff p.2) (hZ q.2 hq_le)
    rw [coeff_epsCoeff] at hz
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hz
    rw [hz, mul_zero]
  have hBelowVan : ∀ u < u_P, ∀ c ≤ a_P, epsCoeff c (epsCoeff u P_circ.evalPoly) = 0 := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ihu =>
      intro hu_uP
      apply hCancelCL _ a_P
      intro c hc_le
      have hconv := hZConv u (lt_trans hu_uP hu_lt)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos u)),
        hL0, Nat.sub_zero] at hconv
      have htail0 : epsCoeff c (∑ w ∈ (Finset.range (u + 1)).erase 0,
          epsCoeff w L_e * epsCoeff (u - w) P_circ.evalPoly) = 0 := by
        ext α
        rw [coeff_epsCoeff, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        refine Finset.sum_eq_zero fun w hw => ?_
        rcases Finset.mem_erase.mp hw with ⟨hw0, hwr⟩
        have hlt_w : u - w < u := by have := Finset.mem_range.mp hwr; omega
        have hz := congrArg (fun q : MvPolynomial (Fin r) F => q.coeff α)
          (hMulVan (epsCoeff w L_e) _ a_P (ihu (u - w) hlt_w (lt_trans hlt_w hu_uP)) c hc_le)
        simpa [coeff_epsCoeff] using hz
      have hrhs0 : epsCoeff c (MvPolynomial.C A_e * epsCoeff u P) = 0 := by
        ext α
        rw [coeff_epsCoeff, MvPolynomial.coeff_C_mul, Polynomial.coeff_mul]
        simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        refine Finset.sum_eq_zero fun q hq => ?_
        have hq_eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
        rw [coeff_epsCoeff]
        by_cases hlt_a : q.2 < a_P
        · rw [hP_van α u q.2 hlt_a, mul_zero]
        · have heq_a : q.2 = a_P := by omega
          rw [heq_a]
          have hp0_u := congrArg (fun q : MvPolynomial (Fin r) F => q.coeff α) (hu_van u hu_uP)
          rw [← (evalEps0_liftYZ_commutes (F := F) (r := r)).2.1 u (yzStripEps a_P P),
            coeff_epsCoeff, coeff_epsCoeff] at hp0_u
          simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hp0_u
          have hP_coeff :=
            congrArg (fun Q => ((Q.coeff α).coeff u).coeff (yzEpsOrder P)) hP_eq
          simp only [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow_mul', le_rfl, ↓reduceIte, Nat.sub_self] at hP_coeff
          dsimp only [a_P] at hp0_u ⊢
          rw [hP_coeff, hp0_u, mul_zero]
      have hc_sum := congrArg (epsCoeff c) hconv
      rw [epsCoeff_add, htail0, add_zero, hrhs0] at hc_sum
      exact hc_sum
  have hConvUP := hZConv u_P hu_lt
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos u_P)),
    hL0, Nat.sub_zero] at hConvUP
  have hTailUP : ∀ c ≤ a_P, epsCoeff c (∑ w ∈ (Finset.range (u_P + 1)).erase 0,
      epsCoeff w L_e * epsCoeff (u_P - w) P_circ.evalPoly) = 0 := by
    intro c hc_le
    ext α
    rw [coeff_epsCoeff, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    refine Finset.sum_eq_zero fun w hw => ?_
    rcases Finset.mem_erase.mp hw with ⟨hw0, hwr⟩
    have hlt_w : u_P - w < u_P := by have := Finset.mem_range.mp hwr; omega
    have hz := congrArg (fun q : MvPolynomial (Fin r) F => q.coeff α)
      (hMulVan (epsCoeff w L_e) _ a_P (hBelowVan (u_P - w) hlt_w) c hc_le)
    simpa [coeff_epsCoeff] using hz
  have hAtVan : ∀ c < a_P, epsCoeff c (epsCoeff u_P P_circ.evalPoly) = 0 := by
    intro c hc
    refine hCancelCL _ c (fun m hm => ?_) c le_rfl
    have hc_eq := congrArg (epsCoeff m) hConvUP
    rw [epsCoeff_add, hTailUP m (le_trans hm (Nat.le_of_lt hc)), add_zero] at hc_eq
    rw [hc_eq]
    ext α
    rw [coeff_epsCoeff, MvPolynomial.coeff_C_mul, Polynomial.coeff_mul]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq_lt : q.2 < a_P := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      omega
    rw [coeff_epsCoeff, hP_van α u_P q.2 hq_lt, mul_zero]
  have hAtLead : MvPolynomial.C (c_L.coeff 0) * epsCoeff a_P (epsCoeff u_P P_circ.evalPoly) =
      MvPolynomial.C (A_e.coeff 0) * epsCoeff u_P p₀ := by
    have hc_eq := congrArg (epsCoeff a_P) hConvUP
    rw [epsCoeff_add, hTailUP a_P le_rfl, add_zero] at hc_eq
    ext α
    have hα_eq := congrArg (fun q : MvPolynomial (Fin r) F => q.coeff α) hc_eq
    rw [coeff_epsCoeff, MvPolynomial.coeff_C_mul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos a_P))] at hα_eq
    have hlhs_er : (∑ m ∈ (Finset.range (a_P + 1)).erase 0,
        c_L.coeff m * ((epsCoeff u_P P_circ.evalPoly).coeff α).coeff (a_P - m)) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rcases Finset.mem_erase.mp hm with ⟨hm0, hmr⟩
      have hz := congrArg (fun q : MvPolynomial (Fin r) F => q.coeff α)
        (hAtVan (a_P - m) (by have := Finset.mem_range.mp hmr; omega))
      rw [coeff_epsCoeff] at hz
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hz
      rw [hz, mul_zero]
    rw [hlhs_er, add_zero] at hα_eq
    dsimp only at hα_eq
    rw [Nat.sub_zero, coeff_epsCoeff, coeff_epsCoeff, MvPolynomial.coeff_C_mul,
      Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos a_P))] at hα_eq
    have hrhs_er : (∑ m ∈ (Finset.range (a_P + 1)).erase 0,
        A_e.coeff m * ((epsCoeff u_P P).coeff α).coeff (a_P - m)) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rcases Finset.mem_erase.mp hm with ⟨hm0, hmr⟩
      rw [coeff_epsCoeff, hP_van α u_P (a_P - m) (by have := Finset.mem_range.mp hmr; omega),
        mul_zero]
    rw [hrhs_er, add_zero] at hα_eq
    dsimp only at hα_eq
    rw [Nat.sub_zero] at hα_eq
    have hP_aP : ((epsCoeff u_P P).coeff α).coeff a_P =
        (epsCoeff u_P p₀).coeff α := by
      rw [coeff_epsCoeff,
        ← (evalEps0_liftYZ_commutes (F := F) (r := r)).2.1 u_P (yzStripEps a_P P),
        coeff_epsCoeff, coeff_epsCoeff]
      have hc := congrArg (fun Q => ((Q.coeff α).coeff u_P).coeff (yzEpsOrder P)) hP_eq
      simp only [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_mul', le_rfl, ↓reduceIte, Nat.sub_self] at hc
      exact hc
    rw [hP_aP] at hα_eq
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_epsCoeff, coeff_epsCoeff]
    exact hα_eq
  rcases DiagCircuit.extractZCoeff_spec F P_circ hExp hZ hN_z u_P with ⟨hExtE, hExtM⟩
  let D_ext := P_circ.extractZCoeff F N_z u_P
  have hBorderRaw :
      HasBorderDiag F r ((N_z + 1) * sP) E (epsCoeff a_P (epsCoeff u_P P_circ.evalPoly)) := by
    refine ⟨a_P, D_ext, hExtM, ?_⟩
    rw [hExtE]
    exact (borderApproximatesAt_iff_epsCoeff _ _ a_P).mpr ⟨hAtVan, rfl⟩
  have hScaleEq : epsCoeff u_P p₀ =
      MvPolynomial.C ((A_e.coeff 0)⁻¹ * c_L.coeff 0) *
        epsCoeff a_P (epsCoeff u_P P_circ.evalPoly) := by
    have h1 := congrArg (fun Q => MvPolynomial.C ((A_e.coeff 0)⁻¹) * Q) hAtLead
    simp only [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hAe0, map_one, one_mul] at h1
    exact h1.symm
  rw [hScaleEq]
  exact (hasBorderDiag_closure_rules (F := F) (n := r)).2.2.1 _ hBorderRaw

/-! ## 3. Differentiation Directions, `YZGate`, and `DLogRatAST` Compilation -/

/-- Formal differentiation direction in `YZPoly F r`: either `∂_z` (`.z`) or `∂_{y_v}` (`.y v`). -/
inductive DerivDir (r : ℕ) : Type
  /-- Differentiation with respect to the homogenizing parameter `z`. -/
  | z : DerivDir r
  /-- Partial differentiation with respect to variable `y_v`. -/
  | y : Fin r → DerivDir r

/-- Apply `dir : DerivDir r` (`derivZPoly` or `MvPolynomial.pderiv v`) to `P : YZPoly F r`. -/
noncomputable def applyDerivDir {F : Type*} [CommSemiring F] {r : ℕ}
    (dir : DerivDir r) (P : YZPoly F r) : YZPoly F r :=
  match dir with
  | .z => derivZPoly P
  | .y v => MvPolynomial.pderiv v P

/-- Apply the corresponding `ε`-free derivative (`derivZPoly` or `pderiv v`) on `(F[z])[y]`. -/
noncomputable def applyDerivDirEps0 {F : Type*} [CommSemiring F] {r : ℕ}
    (dir : DerivDir r) (p : MvPolynomial (Fin r) (Polynomial F)) :
    MvPolynomial (Fin r) (Polynomial F) :=
  match dir with
  | .z => derivZPoly p
  | .y v => MvPolynomial.pderiv v p

/-- Leibniz, `ε`-scalar annihilation, and `evalEps0` / `liftYZ` commutation laws for
`applyDerivDir`. -/
theorem applyDerivDir_rules {F : Type*} [CommRing F] {r : ℕ} (dir : DerivDir r) :
    (∀ c : Polynomial F, applyDerivDir dir (MvPolynomial.C (Polynomial.C c) : YZPoly F r) = 0) ∧
    (∀ P Q : YZPoly F r, applyDerivDir dir (P + Q) = applyDerivDir dir P + applyDerivDir dir Q) ∧
    (∀ P Q : YZPoly F r, applyDerivDir dir (P - Q) = applyDerivDir dir P - applyDerivDir dir Q) ∧
    (∀ P Q : YZPoly F r,
      applyDerivDir dir (P * Q) = applyDerivDir dir P * Q + P * applyDerivDir dir Q) ∧
    (∀ P : YZPoly F r, evalEps0 (applyDerivDir dir P) = applyDerivDirEps0 dir (evalEps0 P)) ∧
    (∀ p : MvPolynomial (Fin r) (Polynomial F),
      applyDerivDir dir (liftYZ p) = liftYZ (applyDerivDirEps0 dir p)) ∧
    (∀ {K : ℕ} {P Q : YZPoly F r},
      ModZPow (K + 1) P Q → ModZPow K (applyDerivDir dir P) (applyDerivDir dir Q)) := by
  rcases derivZPoly_rules (R := Polynomial F) (n := r) with ⟨_, hdC, _, hdAdd, hdMul⟩
  rcases evalEps0_liftYZ_commutes (F := F) (r := r) with ⟨_, _, hevY, hevZ, hliY, hliZ⟩
  rcases modZPow_rules (F := F) (r := r) with ⟨_, _, _, hModMono, _, hModY, hModZ⟩
  have hdSub : ∀ P Q : YZPoly F r, derivZPoly (P - Q) = derivZPoly P - derivZPoly Q := by
    intro P Q
    have h1 := hdAdd (P - Q) Q
    rw [sub_add_cancel] at h1
    exact eq_sub_of_add_eq h1.symm
  cases dir with
  | z =>
    dsimp only [applyDerivDir, applyDerivDirEps0]
    refine ⟨?_, hdAdd, hdSub, hdMul, hevZ, hliZ, fun h => hModZ h⟩
    intro c
    rw [hdC, Polynomial.derivative_C, map_zero]
  | y v =>
    dsimp only [applyDerivDir, applyDerivDirEps0]
    refine ⟨fun _ => MvPolynomial.pderiv_C,
      fun P Q => map_add (MvPolynomial.pderiv v) P Q,
      fun P Q => map_sub (MvPolynomial.pderiv v) P Q,
      fun P Q => by rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring,
      hevY v, hliY v, fun h => hModY v (hModMono (Nat.le_succ _) h)⟩

/-- Factor product `∏_{j < fanin} (factors j).evalPoly` in `YZPoly F r` after variable scaling. -/
structure YZGate (F : Type*) [CommSemiring F] (r : ℕ) : Type _ where
  /-- Number of affine-linear factors. -/
  fanin : ℕ
  /-- Affine-linear factors over `F[ε][z]`. -/
  factors : Fin fanin → AffineForm (Polynomial (Polynomial F)) r

/-- Structural validity of a `YZGate`: every factor has a `z`-free constant term invertible at
`ε = 0`, and every linear coefficient is divisible by `z` of `z`-degree at most `2`. -/
def YZGate.ValidYZGate {F : Type*} [CommSemiring F] {r : ℕ} (G : YZGate F r) : Prop :=
  ∀ j : Fin G.fanin,
    (G.factors j).constCoeff.natDegree = 0 ∧
    (((G.factors j).constCoeff.coeff 0).coeff 0) ≠ 0 ∧
    ∀ w : Fin r,
      ((G.factors j).linCoeff w).coeff 0 = 0 ∧
      ((G.factors j).linCoeff w).natDegree ≤ 2

/-- Evaluate a `YZGate` to the product `∏ j, (G.factors j).evalPoly` in `YZPoly F r`. -/
noncomputable def YZGate.evalProd {F : Type*} [CommSemiring F] {r : ℕ}
    (G : YZGate F r) : YZPoly F r :=
  ∏ j : Fin G.fanin, (G.factors j).evalPoly

/-- Evaluate a `List (YZGate F r)` to the product of `YZGate.evalProd` across the list. -/
noncomputable def evalYZGateList {F : Type*} [CommSemiring F] {r : ℕ}
    (L : List (YZGate F r)) : YZPoly F r :=
  (L.map YZGate.evalProd).prod

/-- Abstract syntax tree for rational expressions generated by `ε`-scalars, logarithmic derivatives
of `YZGate` products, ring operations, and quotient derivatives. -/
inductive DLogRatAST (F : Type*) [CommSemiring F] (r : ℕ) : Type _
  /-- Constant `ε`-polynomial scalar `c(ε)`. -/
  | epsScale : Polynomial F → DLogRatAST F r
  /-- Logarithmic derivative `D(U) / U` of a `YZGate` list product `U`. -/
  | dlogProd : DerivDir r → List (YZGate F r) → DLogRatAST F r
  /-- Sum of two rational expressions. -/
  | add : DLogRatAST F r → DLogRatAST F r → DLogRatAST F r
  /-- Product of two rational expressions. -/
  | mul : DLogRatAST F r → DLogRatAST F r → DLogRatAST F r
  /-- Quotient of two rational expressions. -/
  | div : DLogRatAST F r → DLogRatAST F r → DLogRatAST F r
  /-- Quotient-rule derivative along a direction `dir : DerivDir r`. -/
  | deriv : DerivDir r → DLogRatAST F r → DLogRatAST F r

/-- Exact polynomial numerator and denominator `(p_ex, q_ex)` of `e : DLogRatAST F r` in
`YZPoly F r`. -/
noncomputable def evalExactAST {F : Type*} [CommRing F] {r : ℕ} :
    DLogRatAST F r → YZPoly F r × YZPoly F r
  | .epsScale c => (MvPolynomial.C (Polynomial.C c), 1)
  | .dlogProd dir L =>
    let U := evalYZGateList L
    (applyDerivDir dir U, U)
  | .add e₁ e₂ =>
    let (p₁, q₁) := evalExactAST e₁
    let (p₂, q₂) := evalExactAST e₂
    (p₁ * q₂ + p₂ * q₁, q₁ * q₂)
  | .mul e₁ e₂ =>
    let (p₁, q₁) := evalExactAST e₁
    let (p₂, q₂) := evalExactAST e₂
    (p₁ * p₂, q₁ * q₂)
  | .div e₁ e₂ =>
    let (p₁, q₁) := evalExactAST e₁
    let (p₂, q₂) := evalExactAST e₂
    (p₁ * q₂, q₁ * p₂)
  | .deriv dir e₁ =>
    let (p₁, q₁) := evalExactAST e₁
    (applyDerivDir dir p₁ * q₁ - p₁ * applyDerivDir dir q₁, q₁ * q₁)

/-- Well-formedness predicate on `DLogRatAST`: every `YZGate` inside every `dlogProd` leaf is
valid. -/
def DLogRatAST.ValidAST {F : Type*} [CommSemiring F] {r : ℕ} : DLogRatAST F r → Prop
  | .epsScale _ => True
  | .dlogProd _ L => ∀ G ∈ L, G.ValidYZGate
  | .add e₁ e₂ | .mul e₁ e₂ | .div e₁ e₂ => e₁.ValidAST ∧ e₂.ValidAST
  | .deriv _ e₁ => e₁.ValidAST

/-- Derivative nesting depth `e.derivDepth`, bounding the `z`-truncation loss `N - e.derivDepth`. -/
def DLogRatAST.derivDepth {F : Type*} [CommSemiring F] {r : ℕ} : DLogRatAST F r → ℕ
  | .epsScale _ | .dlogProd _ _ => 0
  | .add e₁ e₂ | .mul e₁ e₂ | .div e₁ e₂ => max e₁.derivDepth e₂.derivDepth
  | .deriv _ e₁ => e₁.derivDepth + 1

/-- Upper bound `e.zDegBound` on the exact `z`-degrees of `(evalExactAST e).1` and `.2`. -/
def DLogRatAST.zDegBound {F : Type*} [CommSemiring F] {r : ℕ} : DLogRatAST F r → ℕ
  | .epsScale _ => 0
  | .dlogProd _ L => 2 * (L.map YZGate.fanin).sum
  | .add e₁ e₂ | .mul e₁ e₂ | .div e₁ e₂ => e₁.zDegBound + e₂.zDegBound
  | .deriv _ e₁ => 2 * e₁.zDegBound

/-- Upper bound `e.expBound N` on `maxExp` of compiled `(P_circ, Q_circ)` at truncation `N`. -/
def DLogRatAST.expBound {F : Type*} [CommSemiring F] {r : ℕ} (N : ℕ) : DLogRatAST F r → ℕ
  | .epsScale _ => 0
  | .dlogProd _ _ => N
  | .add e₁ e₂ | .mul e₁ e₂ | .div e₁ e₂ => e₁.expBound N + e₂.expBound N
  | .deriv _ e₁ => 2 * e₁.expBound N

/-- Upper bound `e.cZBound` on the syntactic coefficient `z`-degree of compiled
`(P_circ, Q_circ)`. -/
def DLogRatAST.cZBound {F : Type*} [CommSemiring F] {r : ℕ} : DLogRatAST F r → ℕ
  | .epsScale _ => 0
  | .dlogProd _ _ => 2
  | .add e₁ e₂ | .mul e₁ e₂ | .div e₁ e₂ => e₁.cZBound + e₂.cZBound
  | .deriv _ e₁ => 2 * e₁.cZBound + 2

/-- Upper bound `e.sizeBound N` on the sizes `sP, sQ` of compiled `(P_circ, Q_circ)` at
truncation `N`. -/
def DLogRatAST.sizeBound {F : Type*} [CommSemiring F] {r : ℕ} (N : ℕ) : DLogRatAST F r → ℕ
  | .epsScale _ => 1
  | .dlogProd _ L => (L.map YZGate.fanin).sum * N * (N + 1) + 1
  | .add e₁ e₂ => 2 * e₁.sizeBound N * e₂.sizeBound N * (e₁.expBound N + e₂.expBound N + 1)
  | .mul e₁ e₂ | .div e₁ e₂ =>
    e₁.sizeBound N * e₂.sizeBound N * (e₁.expBound N + e₂.expBound N + 1)
  | .deriv _ e₁ => 2 * (e₁.sizeBound N) ^ 2 * (e₁.expBound N + 2) * (2 * e₁.expBound N + 1)

/-- Exact `z`-degree bound `((evalExactAST e).1.coeff α).natDegree ≤ e.zDegBound` and similarly
for `.2`. -/
theorem evalExactAST_zDeg_le {F : Type*} [CommRing F] {r : ℕ}
    {e : DLogRatAST F r} (he : e.ValidAST) :
    (∀ α, ((evalExactAST e).1.coeff α).natDegree ≤ e.zDegBound) ∧
    (∀ α, ((evalExactAST e).2.coeff α).natDegree ≤ e.zDegBound) := by
  have hMulDeg : ∀ {P Q : YZPoly F r} {d₁ d₂ : ℕ},
      (∀ α, (P.coeff α).natDegree ≤ d₁) →
      (∀ α, (Q.coeff α).natDegree ≤ d₂) →
      ∀ α, ((P * Q).coeff α).natDegree ≤ d₁ + d₂ := by
    intro P Q d₁ d₂ hP hQ α
    classical
    rw [MvPolynomial.coeff_mul]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
    exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (hP p.1) (hQ p.2))
  have hAddDeg : ∀ {P Q : YZPoly F r} {d : ℕ},
      (∀ α, (P.coeff α).natDegree ≤ d) →
      (∀ α, (Q.coeff α).natDegree ≤ d) →
      (∀ α, ((P + Q).coeff α).natDegree ≤ d) ∧
      (∀ α, ((P - Q).coeff α).natDegree ≤ d) := by
    intro P Q d hP hQ
    refine ⟨fun α => ?_, fun α => ?_⟩
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (hP α) (hQ α))
    · rw [MvPolynomial.coeff_sub]
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (hP α) (hQ α))
  have hDerivDeg : ∀ (dir : DerivDir r) {P : YZPoly F r} {d : ℕ},
      (∀ α, (P.coeff α).natDegree ≤ d) →
      ∀ α, ((applyDerivDir dir P).coeff α).natDegree ≤ d := by
    intro dir P d hP α
    cases dir with
    | z =>
      dsimp [applyDerivDir]
      rw [(derivZPoly_rules (R := Polynomial F) (n := r)).1]
      exact le_trans (Polynomial.natDegree_derivative_le _) (le_trans (Nat.sub_le _ _) (hP α))
    | y v =>
      dsimp [applyDerivDir]
      rw [MvPolynomial.coeff_pderiv, ← Nat.cast_add_one, ← Polynomial.C_eq_natCast]
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, add_zero]
      exact hP _
  induction e with
  | epsScale c =>
    refine ⟨fun α => ?_, fun α => ?_⟩ <;>
    · dsimp [evalExactAST, DLogRatAST.zDegBound]
      try rw [MvPolynomial.coeff_C]
      try rw [MvPolynomial.coeff_one]
      split_ifs <;> simp
  | dlogProd dir L =>
    have hGateDeg : ∀ G : YZGate F r, G.ValidYZGate →
        ∀ α, (G.evalProd.coeff α).natDegree ≤ 2 * G.fanin := by
      intro G hG
      unfold YZGate.evalProd
      have hFin : ∀ (S : Finset (Fin G.fanin)),
          ∀ α, ((∏ j ∈ S, (G.factors j).evalPoly).coeff α).natDegree ≤ 2 * S.card := by
        classical
        intro S
        induction S using Finset.induction_on with
        | empty => intro α; rw [Finset.prod_empty, MvPolynomial.coeff_one]; split_ifs <;> simp
        | @insert j S hj ih =>
          intro α
          rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.mul_succ,
            add_comm (2 * S.card)]
          refine hMulDeg (fun β => ?_) ih α
          rcases hG j with ⟨hc0, _, hlin⟩
          unfold AffineForm.evalPoly
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C]
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · split_ifs <;> [omega; simp]
          · rw [MvPolynomial.coeff_sum]
            refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun w _ => ?_
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial,
              mul_ite, mul_one, mul_zero]
            split_ifs <;> [exact (hlin w).2; simp]
      simpa using hFin Finset.univ
    have hListDeg : ∀ (S_L : List (YZGate F r)), (∀ G ∈ S_L, G.ValidYZGate) →
        ∀ α, ((evalYZGateList S_L).coeff α).natDegree ≤ 2 * (S_L.map YZGate.fanin).sum := by
      intro S_L
      induction S_L with
      | nil =>
        intro _ α
        simp only [evalYZGateList, List.map_nil, List.prod_nil, List.sum_nil, mul_zero,
          MvPolynomial.coeff_one]
        split_ifs <;> simp
      | cons hd tl ih =>
        intro hValid α
        simp only [evalYZGateList, List.map_cons, List.prod_cons, List.sum_cons, Nat.mul_add]
        exact hMulDeg (hGateDeg hd (hValid hd List.mem_cons_self))
          (ih fun G hG => hValid G (List.mem_cons_of_mem _ hG)) α
    have hU := hListDeg L he
    exact ⟨hDerivDeg dir hU, hU⟩
  | add e₁ e₂ ih₁ ih₂ =>
    rcases ih₁ he.1 with ⟨hp₁, hq₁⟩
    rcases ih₂ he.2 with ⟨hp₂, hq₂⟩
    dsimp [evalExactAST, DLogRatAST.zDegBound]
    refine ⟨?_, hMulDeg hq₁ hq₂⟩
    exact (hAddDeg (hMulDeg hp₁ hq₂) (by rw [add_comm]; exact hMulDeg hp₂ hq₁)).1
  | mul e₁ e₂ ih₁ ih₂ =>
    rcases ih₁ he.1 with ⟨hp₁, hq₁⟩
    rcases ih₂ he.2 with ⟨hp₂, hq₂⟩
    exact ⟨hMulDeg hp₁ hp₂, hMulDeg hq₁ hq₂⟩
  | div e₁ e₂ ih₁ ih₂ =>
    rcases ih₁ he.1 with ⟨hp₁, hq₁⟩
    rcases ih₂ he.2 with ⟨hp₂, hq₂⟩
    exact ⟨hMulDeg hp₁ hq₂, hMulDeg hq₁ hp₂⟩
  | deriv dir e₁ ih₁ =>
    rcases ih₁ he with ⟨hp₁, hq₁⟩
    dsimp [evalExactAST, DLogRatAST.zDegBound]
    rw [two_mul]
    exact ⟨(hAddDeg (hMulDeg (hDerivDeg dir hp₁) hq₁) (hMulDeg hp₁ (hDerivDeg dir hq₁))).2,
      hMulDeg hq₁ hq₁⟩

/-- **Truncated Geometric `dlogProd` Leaf Compilation**:
Compiles `DLogRatAST.dlogProd dir L` at truncation order `N ≥ 1` into a `DiagCircuit` pair
`(P_circ, Q_circ)` satisfying `ModZPow N (U * P_circ.evalPoly) (C (C A_e) * applyDerivDir dir U)`
and `ModZPow N (U * Q_circ.evalPoly) (C (C A_e) * U)`. -/
theorem dlogProd_leaf_compile_spec {F : Type*} [Field F] [CharZero F] {r : ℕ}
    (dir : DerivDir r) (L : List (YZGate F r)) (hValid : ∀ G ∈ L, G.ValidYZGate)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ (sP sQ : ℕ)
      (P_circ : DiagCircuit (Polynomial (Polynomial F)) r sP)
      (Q_circ : DiagCircuit (Polynomial (Polynomial F)) r sQ)
      (c_L A_e : Polynomial F),
      sP ≤ (L.map YZGate.fanin).sum * N * (N + 1) + 1 ∧
      sQ ≤ (L.map YZGate.fanin).sum * N * (N + 1) + 1 ∧
      P_circ.maxExp ≤ N ∧ Q_circ.maxExp ≤ N ∧
      P_circ.HasZDegBound 2 2 ∧ Q_circ.HasZDegBound 2 2 ∧
      c_L.coeff 0 ≠ 0 ∧ A_e.coeff 0 ≠ 0 ∧
      epsCoeff 0 (evalYZGateList L) = MvPolynomial.C c_L ∧
      ModZPow N (evalYZGateList L * P_circ.evalPoly)
        (MvPolynomial.C (Polynomial.C A_e) * applyDerivDir dir (evalYZGateList L)) ∧
      ModZPow N (evalYZGateList L * Q_circ.evalPoly)
        (MvPolynomial.C (Polynomial.C A_e) * evalYZGateList L) := by
  rcases applyDerivDir_rules (F := F) (r := r) dir with ⟨_, _, _, hdMul, _, _, _⟩
  rcases modZPow_rules (F := F) (r := r) with ⟨hModRefl, _, _, _, hModOps, _, _⟩
  let flatGate : YZGate F r → List (AffineForm (Polynomial (Polynomial F)) r) :=
    fun G => List.ofFn G.factors
  let fs : List (AffineForm (Polynomial (Polynomial F)) r) := L.flatMap flatGate
  have hfs_len : fs.length = (L.map YZGate.fanin).sum := by
    have hgen : ∀ L₀ : List (YZGate F r),
        (L₀.flatMap flatGate).length = (L₀.map YZGate.fanin).sum := by
      intro L₀; induction L₀ with
      | nil => simp
      | cons G tl ih =>
        rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
        dsimp [flatGate]
        rw [List.length_ofFn]
    exact hgen L
  have hfs_prod : (fs.map AffineForm.evalPoly).prod = evalYZGateList L := by
    have hgen : ∀ L₀ : List (YZGate F r),
        ((L₀.flatMap flatGate).map AffineForm.evalPoly).prod = evalYZGateList L₀ := by
      intro L₀; induction L₀ with
      | nil => simp [evalYZGateList]
      | cons G tl ih =>
        rw [List.flatMap_cons, List.map_append, List.prod_append, evalYZGateList,
          List.map_cons, List.prod_cons, ← evalYZGateList, ih]
        refine congrArg₂ (· * ·) ?_ rfl
        dsimp [flatGate, YZGate.evalProd]
        rw [List.map_ofFn, List.prod_ofFn]
        rfl
    exact hgen L
  have hfs_valid : ∀ ℓ ∈ fs,
      ℓ.constCoeff.natDegree = 0 ∧
      ((ℓ.constCoeff.coeff 0).coeff 0) ≠ 0 ∧
      ∀ w : Fin r, (ℓ.linCoeff w).coeff 0 = 0 ∧ (ℓ.linCoeff w).natDegree ≤ 2 := by
    intro ℓ hℓ
    rcases List.mem_flatMap.mp hℓ with ⟨G, hG_mem, hℓ_G⟩
    rcases List.mem_ofFn.mp hℓ_G with ⟨j, rfl⟩
    exact hValid G hG_mem j
  have hSingleFac : ∀ ℓ : AffineForm (Polynomial (Polynomial F)) r,
      (ℓ.constCoeff.natDegree = 0 ∧ ((ℓ.constCoeff.coeff 0).coeff 0) ≠ 0 ∧
        ∀ w : Fin r, (ℓ.linCoeff w).coeff 0 = 0 ∧ (ℓ.linCoeff w).natDegree ≤ 2) →
      ∃ (P_1 : DiagCircuit (Polynomial (Polynomial F)) r (N * (N + 1)))
        (c₀ : Polynomial F),
        c₀.coeff 0 ≠ 0 ∧
        epsCoeff 0 ℓ.evalPoly = MvPolynomial.C c₀ ∧
        P_1.maxExp ≤ N ∧
        P_1.HasZDegBound 2 2 ∧
        ModZPow N (ℓ.evalPoly * P_1.evalPoly)
          (MvPolynomial.C (Polynomial.C (c₀ ^ N)) * applyDerivDir dir ℓ.evalPoly) := by
    intro ℓ ⟨hc_deg, hc_nz, hlin⟩
    let c₀ : Polynomial F := ℓ.constCoeff.coeff 0
    have hc_eq : ℓ.constCoeff = Polynomial.C c₀ :=
      Polynomial.eq_C_of_natDegree_eq_zero hc_deg
    have hℓ_eps0 : epsCoeff 0 ℓ.evalPoly = MvPolynomial.C c₀ := by
      ext1 α
      rw [coeff_epsCoeff, AffineForm.evalPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_C, MvPolynomial.coeff_C, Polynomial.coeff_add]
      have hlin0 : ((∑ i : Fin r,
          MvPolynomial.C (ℓ.linCoeff i) * MvPolynomial.X i).coeff α).coeff 0 = 0 := by
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial]
        split_ifs with hα
        · rw [mul_one]; exact (hlin w).1
        · simp
      rw [hlin0, add_zero]
      split_ifs <;> simp [c₀]
    let negB : AffineForm (Polynomial (Polynomial F)) r :=
      { constCoeff := 0, linCoeff := fun w => -ℓ.linCoeff w }
    let D_inv : DiagCircuit (Polynomial (Polynomial F)) r N :=
      { terms := fun t =>
          { coeff := Polynomial.C (c₀ ^ (N - 1 - t.val))
            exp := t.val
            base := negB } }
    have hDinv_exp : D_inv.maxExp ≤ N - 1 := by
      unfold DiagCircuit.maxExp
      rw [Finset.sup_le_iff]; intro t _; dsimp [D_inv]; omega
    have hDinv_Z : D_inv.HasZDegBound 0 2 := by
      intro t; dsimp [D_inv, negB]
      refine ⟨(Polynomial.natDegree_C _).le, by simp, fun w => ?_⟩
      rw [Polynomial.natDegree_neg]; exact (hlin w).2
    have hNegB_divZ : ∃ B_q : YZPoly F r,
        negB.evalPoly = MvPolynomial.C Polynomial.X * B_q := by
      have hshift : ∀ w : Fin r,
          -ℓ.linCoeff w = Polynomial.X * polyShiftDown 1 (-ℓ.linCoeff w) := by
        intro w
        have h1 := (X_pow_mul_polyShiftDown (m := 1) (p := -ℓ.linCoeff w) fun j hj => by
          have hj0 : j = 0 := by omega
          subst hj0; rw [Polynomial.coeff_neg, (hlin w).1, neg_zero]).symm
        rwa [pow_one] at h1
      refine ⟨∑ w : Fin r, MvPolynomial.C (polyShiftDown 1 (-ℓ.linCoeff w)) * MvPolynomial.X w, ?_⟩
      unfold AffineForm.evalPoly; dsimp [negB]
      rw [map_zero, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← mul_assoc, ← MvPolynomial.C_mul, ← hshift w]
    have hDinv_mod : ModZPow N (ℓ.evalPoly * D_inv.evalPoly)
        (MvPolynomial.C (Polynomial.C (c₀ ^ N))) := by
      let a_yz : YZPoly F r := MvPolynomial.C (Polynomial.C c₀)
      let u_yz : YZPoly F r := negB.evalPoly
      have hℓ_split : ℓ.evalPoly = a_yz - u_yz := by
        apply eq_sub_iff_add_eq.mpr
        dsimp only [a_yz, u_yz, negB]
        unfold AffineForm.evalPoly
        dsimp only
        rw [hc_eq, map_zero, zero_add, add_assoc, ← Finset.sum_add_distrib]
        have hz : (∑ x : Fin r, (MvPolynomial.C (ℓ.linCoeff x) * MvPolynomial.X x +
            MvPolynomial.C (-ℓ.linCoeff x) * MvPolynomial.X x)) = 0 := by
          refine Finset.sum_eq_zero fun w _ => ?_
          rw [← add_mul, ← MvPolynomial.C_add, add_neg_cancel, map_zero, zero_mul]
        rw [hz, add_zero]
      have hDinv_sum : D_inv.evalPoly =
          ∑ m ∈ Finset.range N, a_yz ^ (N - 1 - m) * u_yz ^ m := by
        unfold DiagCircuit.evalPoly DiagTerm.evalPoly
        dsimp only [D_inv, a_yz, u_yz]
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_pow Polynomial.C, map_pow MvPolynomial.C]
      have hTele : ∀ (R_t : Type _) [CommRing R_t] (a_t u_t : R_t) (M_t : ℕ), 1 ≤ M_t →
          (a_t - u_t) * (∑ m ∈ Finset.range M_t, a_t ^ (M_t - 1 - m) * u_t ^ m) =
            a_t ^ M_t - u_t ^ M_t := by
        intro R_t _ a_t u_t M_t hMt
        obtain ⟨k, rfl⟩ : ∃ k, M_t = k + 1 := ⟨M_t - 1, by omega⟩
        clear hMt
        induction k with
        | zero => simp
        | succ k ih =>
          have hSplit : (∑ m ∈ Finset.range (k + 1 + 1), a_t ^ (k + 1 + 1 - 1 - m) * u_t ^ m) =
              a_t * (∑ m ∈ Finset.range (k + 1), a_t ^ (k + 1 - 1 - m) * u_t ^ m) +
                u_t ^ (k + 1) := by
            rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
              Finset.mul_sum]
            refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m hm => ?_) rfl
            have hm_lt : m < k + 1 := Finset.mem_range.mp hm
            have hexp : k + 1 - m = (k - m) + 1 := by omega
            simp only [Nat.add_sub_cancel]
            rw [hexp, pow_succ', mul_assoc]
          rw [hSplit, mul_add]
          have h1 : (a_t - u_t) *
              (a_t * ∑ m ∈ Finset.range (k + 1), a_t ^ (k + 1 - 1 - m) * u_t ^ m) =
              a_t * ((a_t - u_t) *
                ∑ m ∈ Finset.range (k + 1), a_t ^ (k + 1 - 1 - m) * u_t ^ m) := by ring
          rw [h1, ih]
          ring
      have hProdEq : ℓ.evalPoly * D_inv.evalPoly = a_yz ^ N - u_yz ^ N := by
        rw [hℓ_split, hDinv_sum, hTele (YZPoly F r) a_yz u_yz N hN]
      rcases hNegB_divZ with ⟨B_q, hBq⟩
      intro α u hu
      rw [hProdEq]
      have ha_pow : a_yz ^ N = MvPolynomial.C (Polynomial.C (c₀ ^ N)) := by
        dsimp [a_yz]; rw [← map_pow, ← map_pow]
      rw [ha_pow, MvPolynomial.coeff_sub, Polynomial.coeff_sub]
      have hu_pow0 : ((u_yz ^ N).coeff α).coeff u = 0 := by
        dsimp [u_yz]; rw [hBq, mul_pow, ← map_pow, MvPolynomial.coeff_C_mul,
          Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)]
      rw [hu_pow0, sub_zero]
    have hDnum : ∃ D_num : DiagCircuit (Polynomial (Polynomial F)) r 1,
        D_num.evalPoly = applyDerivDir dir ℓ.evalPoly ∧
        D_num.maxExp ≤ 1 ∧
        D_num.HasZDegBound 2 2 := by
      cases dir with
      | y v =>
        refine ⟨DiagCircuit.constCirc r (ℓ.linCoeff v), ?_, ?_, ?_⟩
        · rw [(DiagCircuit.basic_circ_specs r (ℓ.linCoeff v)).2.1]
          dsimp [applyDerivDir]
          exact (AffineForm.pderiv_evalPoly ℓ v).symm
        · rw [(DiagCircuit.basic_circ_specs r (ℓ.linCoeff v)).2.2.1]; exact Nat.zero_le 1
        · intro _; simp [DiagCircuit.constCirc, (hlin v).2]
      | z =>
        let D_z1 : DiagCircuit (Polynomial (Polynomial F)) r 1 :=
          { terms := fun _ => { coeff := 1, exp := 1, base := ℓ.derivZ } }
        refine ⟨D_z1, ?_, ?_, ?_⟩
        · unfold DiagCircuit.evalPoly DiagTerm.evalPoly; dsimp [D_z1, applyDerivDir]
          rw [Fin.sum_univ_one, pow_one, one_mul]
          rcases derivZPoly_rules (R := Polynomial F) (n := r) with ⟨_, hdC, hdX, hdAdd, hdMul'⟩
          unfold AffineForm.evalPoly AffineForm.derivZ
          rw [hdAdd, hdC]
          refine congrArg₂ (· + ·) rfl ?_
          have hsumZ : ∀ (S : Finset (Fin r)),
              derivZPoly (∑ w ∈ S, MvPolynomial.C (ℓ.linCoeff w) * MvPolynomial.X w) =
                ∑ w ∈ S, MvPolynomial.C (Polynomial.derivative (ℓ.linCoeff w)) *
                  MvPolynomial.X w := by
            classical
            intro S; induction S using Finset.induction_on with
            | empty => ext1 α; rw [(derivZPoly_rules (R := Polynomial F) (n := r)).1]; simp
            | @insert w S hw ih =>
              rw [Finset.sum_insert hw, Finset.sum_insert hw, hdAdd, ih, hdMul', hdC, hdX,
                mul_zero, add_zero]
          exact (hsumZ Finset.univ).symm
        · simp [D_z1, DiagCircuit.maxExp]
        · intro _; dsimp [D_z1, AffineForm.derivZ]
          refine ⟨by simp,
            by have := Polynomial.natDegree_derivative_le ℓ.constCoeff; omega,
            fun w => le_trans (Polynomial.natDegree_derivative_le _)
              (le_trans (Nat.sub_le _ _) (hlin w).2)⟩
    rcases hDnum with ⟨D_num, hDnum_E, hDnum_M, hDnum_Z⟩
    have hSizeEq : 1 * N * (1 + (N - 1) + 1) = N * (N + 1) := by
      have h1 : 1 + (N - 1) + 1 = N + 1 := by omega
      rw [one_mul, h1]
    let P_raw := D_num.mulCirc F 1 (N - 1) D_inv
    rcases DiagCircuit.mulCirc_spec F D_num D_inv hDnum_M hDinv_exp with ⟨hPE, hPM⟩
    have hPZ : P_raw.HasZDegBound (2 + 0) 2 := DiagCircuit.mulCirc_hasZDegBound F hDnum_Z hDinv_Z
    have hcast1 : ∀ {a b : ℕ} (hab : a = b) (D₀ : DiagCircuit (Polynomial (Polynomial F)) r a),
        (hab ▸ D₀).evalPoly = D₀.evalPoly ∧ (hab ▸ D₀).maxExp = D₀.maxExp ∧
        (D₀.HasZDegBound 2 2 → (hab ▸ D₀).HasZDegBound 2 2) := by
      intro a b hab D₀; subst hab; exact ⟨rfl, rfl, id⟩
    let P_1 : DiagCircuit (Polynomial (Polynomial F)) r (N * (N + 1)) := hSizeEq ▸ P_raw
    rcases hcast1 hSizeEq P_raw with ⟨hc1, hc2, hc3⟩
    refine ⟨P_1, c₀, hc_nz, hℓ_eps0, by rw [hc2]; exact le_trans hPM (by omega), hc3 hPZ, ?_⟩
    rw [hc1, hPE, hDnum_E,
      show ℓ.evalPoly * (applyDerivDir dir ℓ.evalPoly * D_inv.evalPoly) =
        (ℓ.evalPoly * D_inv.evalPoly) * applyDerivDir dir ℓ.evalPoly by ring]
    exact (hModOps hDinv_mod (hModRefl N _)).2.2
  have hListInd : ∀ (S_f : List (AffineForm (Polynomial (Polynomial F)) r)),
      (∀ ℓ ∈ S_f, ℓ.constCoeff.natDegree = 0 ∧ ((ℓ.constCoeff.coeff 0).coeff 0) ≠ 0 ∧
        ∀ w : Fin r, (ℓ.linCoeff w).coeff 0 = 0 ∧ (ℓ.linCoeff w).natDegree ≤ 2) →
      ∃ (sP : ℕ) (P_circ : DiagCircuit (Polynomial (Polynomial F)) r sP) (c_L A_e : Polynomial F),
        sP ≤ S_f.length * N * (N + 1) ∧
        P_circ.maxExp ≤ N ∧ P_circ.HasZDegBound 2 2 ∧
        c_L.coeff 0 ≠ 0 ∧ A_e.coeff 0 ≠ 0 ∧
        epsCoeff 0 (S_f.map AffineForm.evalPoly).prod = MvPolynomial.C c_L ∧
        ModZPow N ((S_f.map AffineForm.evalPoly).prod * P_circ.evalPoly)
          (MvPolynomial.C (Polynomial.C A_e) *
            applyDerivDir dir (S_f.map AffineForm.evalPoly).prod) := by
    intro S_f
    induction S_f with
    | nil =>
      intro _
      refine ⟨0, DiagCircuit.zeroCirc _ r, 1, 1, by simp,
        by simp [DiagCircuit.zeroCirc, DiagCircuit.maxExp],
        fun i => Fin.elim0 i, by simp, by simp, ?_, ?_⟩
      · ext1 α; simp [coeff_epsCoeff, MvPolynomial.coeff_one]
        split_ifs <;> simp
      · simp only [List.map_nil, List.prod_nil,
          (DiagCircuit.basic_circ_specs r (0 : Polynomial (Polynomial F))).1, mul_zero]
        have hd1 : applyDerivDir dir (1 : YZPoly F r) = 0 := by
          simpa using (applyDerivDir_rules (F := F) (r := r) dir).1 1
        rw [hd1, mul_zero]
        exact hModRefl N 0
    | cons ℓ tl ih =>
      intro hVal
      rcases hSingleFac ℓ (hVal ℓ List.mem_cons_self) with
        ⟨P_1, c₀, hc₀, hℓ_0, hP1_M, hP1_Z, hP1_mod⟩
      rcases ih (fun ℓ' hℓ' => hVal ℓ' (List.mem_cons_of_mem _ hℓ')) with
        ⟨s_tl, P_tl, c_tl, A_tl, hs_tl, hPtl_M, hPtl_Z, hctl, hAtl, hUtl_0, hPtl_mod⟩
      let P_hd_sc := P_1.scaleScalar (Polynomial.C A_tl)
      let P_tl_sc := P_tl.scaleScalar (Polynomial.C (c₀ ^ N))
      let P_sum := P_hd_sc.addCirc P_tl_sc
      have hScaleZ : ∀ {a : ℕ} (c : Polynomial F) {D : DiagCircuit (Polynomial (Polynomial F)) r a},
          D.HasZDegBound 2 2 → (D.scaleScalar (Polynomial.C c)).HasZDegBound 2 2 := by
        intro a c D hD idx
        rcases hD idx with ⟨hc, hbc, hbl⟩
        refine ⟨?_, hbc, hbl⟩
        dsimp [DiagCircuit.scaleScalar]
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]; exact hc
      have hPsum_Z : P_sum.HasZDegBound 2 2 := by
        intro idx
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · dsimp only [P_sum, P_hd_sc, DiagCircuit.addCirc]
          rw [Fin.append_left]; exact hScaleZ A_tl hP1_Z i
        · dsimp only [P_sum, P_tl_sc, DiagCircuit.addCirc]
          rw [Fin.append_right]; exact hScaleZ (c₀ ^ N) hPtl_Z j
      have hPsum_M : P_sum.maxExp ≤ N := by
        refine le_trans (P_hd_sc.addCirc_spec P_tl_sc).2 (max_le ?_ ?_)
        · rw [(P_1.scaleScalar_spec _).1]; exact hP1_M
        · rw [(P_tl.scaleScalar_spec _).1]; exact hPtl_M
      have hc0N_nz : (c₀ ^ N).coeff 0 ≠ 0 := by
        have h1 : (c₀ ^ N).coeff 0 = (c₀.coeff 0) ^ N := by
          rw [← Polynomial.constantCoeff_apply, map_pow, Polynomial.constantCoeff_apply]
        rw [h1]; exact pow_ne_zero N hc₀
      have hA_cons_nz : (c₀ ^ N * A_tl).coeff 0 ≠ 0 := by
        rw [← Polynomial.constantCoeff_apply, map_mul, Polynomial.constantCoeff_apply,
          Polynomial.constantCoeff_apply]
        exact mul_ne_zero hc0N_nz hAtl
      have hc_cons_nz : (c₀ * c_tl).coeff 0 ≠ 0 := by
        rw [← Polynomial.constantCoeff_apply, map_mul, Polynomial.constantCoeff_apply,
          Polynomial.constantCoeff_apply]
        exact mul_ne_zero hc₀ hctl
      have heps0_mul : ∀ A B : YZPoly F r,
          epsCoeff 0 (A * B) = epsCoeff 0 A * epsCoeff 0 B := by
        have hm : ∀ Q : YZPoly F r,
            epsCoeff 0 Q = MvPolynomial.map Polynomial.constantCoeff Q := by
          intro Q; ext1 α
          rw [coeff_epsCoeff, MvPolynomial.coeff_map, Polynomial.constantCoeff_apply]
        intro A B; rw [hm, hm, hm, map_mul]
      refine ⟨N * (N + 1) + s_tl, P_sum, c₀ * c_tl, c₀ ^ N * A_tl, ?_, hPsum_M, hPsum_Z,
        hc_cons_nz, hA_cons_nz, ?_, ?_⟩
      · simp only [List.length_cons]
        have h1 : (tl.length + 1) * N * (N + 1) = N * (N + 1) + tl.length * N * (N + 1) := by ring
        omega
      · simp only [List.map_cons, List.prod_cons, heps0_mul, hℓ_0, hUtl_0, MvPolynomial.C_mul]
      · simp only [List.map_cons, List.prod_cons]
        let U_tl := (tl.map AffineForm.evalPoly).prod
        rw [(P_hd_sc.addCirc_spec P_tl_sc).1, (P_1.scaleScalar_spec _).2,
          (P_tl.scaleScalar_spec _).2]
        have hIdL : ∀ (l u a p1 c p2 : YZPoly F r),
            (l * u) * (a * p1 + c * p2) = (a * u) * (l * p1) + (c * l) * (u * p2) :=
          fun _ _ _ _ _ _ => by ring
        have hIdR : ∀ (c a dl u l du : YZPoly F r),
            (c * a) * (dl * u + l * du) = (a * u) * (c * dl) + (c * l) * (a * du) :=
          fun _ _ _ _ _ _ => by ring
        have hLHS_eq : (ℓ.evalPoly * U_tl) *
            (MvPolynomial.C (Polynomial.C A_tl) * P_1.evalPoly +
              MvPolynomial.C (Polynomial.C (c₀ ^ N)) * P_tl.evalPoly) =
            (MvPolynomial.C (Polynomial.C A_tl) * U_tl) * (ℓ.evalPoly * P_1.evalPoly) +
              (MvPolynomial.C (Polynomial.C (c₀ ^ N)) * ℓ.evalPoly) * (U_tl * P_tl.evalPoly) :=
          hIdL _ _ _ _ _ _
        have hRHS_eq : MvPolynomial.C (Polynomial.C (c₀ ^ N * A_tl)) *
            applyDerivDir dir (ℓ.evalPoly * U_tl) =
            (MvPolynomial.C (Polynomial.C A_tl) * U_tl) *
              (MvPolynomial.C (Polynomial.C (c₀ ^ N)) * applyDerivDir dir ℓ.evalPoly) +
            (MvPolynomial.C (Polynomial.C (c₀ ^ N)) * ℓ.evalPoly) *
              (MvPolynomial.C (Polynomial.C A_tl) * applyDerivDir dir U_tl) := by
          rw [hdMul, Polynomial.C_mul, MvPolynomial.C_mul]
          exact hIdR _ _ _ _ _ _
        rw [hLHS_eq, hRHS_eq]
        exact (hModOps
          ((hModOps (hModRefl N _) hP1_mod).2.2)
          ((hModOps (hModRefl N _) hPtl_mod).2.2)).1
  rcases hListInd fs hfs_valid with ⟨sP, P_circ, c_L, A_e, hsP, hPM, hPZ, hcL0, hAe0, hEps0, hModP⟩
  rw [hfs_len] at hsP
  rw [hfs_prod] at hEps0 hModP
  let Q_circ : DiagCircuit (Polynomial (Polynomial F)) r 1 :=
    DiagCircuit.constCirc r (Polynomial.C A_e)
  refine ⟨sP, 1, P_circ, Q_circ, c_L, A_e,
    Nat.le_succ_of_le hsP, by omega, hPM,
    by rw [(DiagCircuit.basic_circ_specs r (Polynomial.C A_e)).2.2.1]; exact Nat.zero_le N,
    hPZ, fun _ => by simp [Q_circ, DiagCircuit.constCirc],
    hcL0, hAe0, hEps0, hModP, ?_⟩
  rw [(DiagCircuit.basic_circ_specs r (Polynomial.C A_e)).2.1, mul_comm]
  exact hModRefl N _

/-- **Universal Quotient-Derivative AST Compilation**:
For every valid `e : DLogRatAST F r` and truncation order `N` with `e.derivDepth + 1 ≤ N`,
there exist `DiagCircuit`s `(P_circ, Q_circ)` of sizes `≤ e.sizeBound N`, `maxExp ≤ e.expBound N`,
and `HasZDegBound e.cZBound 2`, together with `L_e : YZPoly F r` (`epsCoeff 0 L_e = C c_L`,
`c_L(0) ≠ 0`) and `A_e : Polynomial F` (`A_e(0) ≠ 0`), such that both `L_e * P_circ ≡ A_e * p_ex`
and `L_e * Q_circ ≡ A_e * q_ex` hold modulo `z^{N - e.derivDepth}`. -/
theorem dlogRatAST_compile_spec {F : Type*} [Field F] [CharZero F] {r : ℕ}
    (e : DLogRatAST F r) (he : e.ValidAST) {N : ℕ} (hN : e.derivDepth + 1 ≤ N) :
    ∃ (sP sQ : ℕ)
      (P_circ : DiagCircuit (Polynomial (Polynomial F)) r sP)
      (Q_circ : DiagCircuit (Polynomial (Polynomial F)) r sQ)
      (L_e : YZPoly F r) (c_L A_e : Polynomial F),
      sP ≤ e.sizeBound N ∧ sQ ≤ e.sizeBound N ∧
      P_circ.maxExp ≤ e.expBound N ∧ Q_circ.maxExp ≤ e.expBound N ∧
      P_circ.HasZDegBound e.cZBound 2 ∧ Q_circ.HasZDegBound e.cZBound 2 ∧
      c_L.coeff 0 ≠ 0 ∧ A_e.coeff 0 ≠ 0 ∧
      epsCoeff 0 L_e = MvPolynomial.C c_L ∧
      ModZPow (N - e.derivDepth) (L_e * P_circ.evalPoly)
        (MvPolynomial.C (Polynomial.C A_e) * (evalExactAST e).1) ∧
      ModZPow (N - e.derivDepth) (L_e * Q_circ.evalPoly)
        (MvPolynomial.C (Polynomial.C A_e) * (evalExactAST e).2) := by
  rcases modZPow_rules (F := F) (r := r) with ⟨hModRefl, _, _, hModMono, hModOps, _, _⟩
  have heps0_mul : ∀ A B : YZPoly F r, epsCoeff 0 (A * B) = epsCoeff 0 A * epsCoeff 0 B := by
    have hm : ∀ Q : YZPoly F r, epsCoeff 0 Q = MvPolynomial.map Polynomial.constantCoeff Q := by
      intro Q; ext1 α
      rw [coeff_epsCoeff, MvPolynomial.coeff_map, Polynomial.constantCoeff_apply]
    intro A B; rw [hm, hm, hm, map_mul]
  have hZMono : ∀ {a c₁ c₂ : ℕ} {D : DiagCircuit (Polynomial (Polynomial F)) r a},
      c₁ ≤ c₂ → D.HasZDegBound c₁ 2 → D.HasZDegBound c₂ 2 := by
    intro a c₁ c₂ D hle hD idx
    rcases hD idx with ⟨hc, hbc, hbl⟩
    exact ⟨le_trans hc hle, hbc, hbl⟩
  induction e with
  | epsScale c =>
    refine ⟨1, 1, DiagCircuit.constCirc r (Polynomial.C c),
      DiagCircuit.oneCirc (Polynomial (Polynomial F)) r, 1, 1, 1,
      le_rfl, le_rfl,
      by simp [DLogRatAST.expBound, DiagCircuit.constCirc, DiagCircuit.maxExp],
      by simp [DLogRatAST.expBound, DiagCircuit.oneCirc, DiagCircuit.constCirc, DiagCircuit.maxExp],
      fun _ => by simp [DiagCircuit.constCirc],
      fun _ => by simp [DiagCircuit.oneCirc, DiagCircuit.constCirc],
      by simp, by simp, ?_, ?_, ?_⟩
    · ext1 α; simp [coeff_epsCoeff, MvPolynomial.coeff_one]
      split_ifs <;> simp
    · simp only [DLogRatAST.derivDepth, Nat.sub_zero, evalExactAST,
        (DiagCircuit.basic_circ_specs r (Polynomial.C c)).2.1, map_one, one_mul]
      exact hModRefl N _
    · simp only [DLogRatAST.derivDepth, Nat.sub_zero, evalExactAST,
        (DiagCircuit.basic_circ_specs r (0 : Polynomial (Polynomial F))).2.2.2.1, map_one, one_mul]
      exact hModRefl N _
  | dlogProd dir L =>
    dsimp [DLogRatAST.derivDepth] at hN
    rcases dlogProd_leaf_compile_spec dir L he hN with
      ⟨sP, sQ, P_circ, Q_circ, c_L, A_e, hsP, hsQ, hPM, hQM, hPZ, hQZ, hcL0, hAe0, hL0, hModP,
        hModQ⟩
    exact ⟨sP, sQ, P_circ, Q_circ, evalYZGateList L, c_L, A_e,
      hsP, hsQ, hPM, hQM, hPZ, hQZ, hcL0, hAe0, hL0, hModP, hModQ⟩
  | add e₁ e₂ ih₁ ih₂ =>
    dsimp [DLogRatAST.derivDepth] at hN
    rcases ih₁ he.1 (by omega) with
      ⟨sP₁, sQ₁, P₁, Q₁, L₁, cL₁, A₁, hsP₁, hsQ₁, hPM₁, hQM₁, hPZ₁, hQZ₁, hcL₁, hA₁, hL0₁,
        hMP₁, hMQ₁⟩
    rcases ih₂ he.2 (by omega) with
      ⟨sP₂, sQ₂, P₂, Q₂, L₂, cL₂, A₂, hsP₂, hsQ₂, hPM₂, hQM₂, hPZ₂, hQZ₂, hcL₂, hA₂, hL0₂,
        hMP₂, hMQ₂⟩
    let E₁ := e₁.expBound N
    let E₂ := e₂.expBound N
    let P_add := (P₁.mulCirc F E₁ E₂ Q₂).addCirc (P₂.mulCirc F E₂ E₁ Q₁)
    let Q_add := Q₁.mulCirc F E₁ E₂ Q₂
    rcases DiagCircuit.mulCirc_spec F P₁ Q₂ hPM₁ hQM₂ with ⟨hE_pq1, hM_pq1⟩
    rcases DiagCircuit.mulCirc_spec F P₂ Q₁ hPM₂ hQM₁ with ⟨hE_pq2, hM_pq2⟩
    rcases DiagCircuit.mulCirc_spec F Q₁ Q₂ hQM₁ hQM₂ with ⟨hE_qq, hM_qq⟩
    have hZ_pq1 := DiagCircuit.mulCirc_hasZDegBound (E₁ := E₁) (E₂ := E₂) F hPZ₁ hQZ₂
    have hZ_pq2 := hZMono (Nat.add_comm _ _).le
      (DiagCircuit.mulCirc_hasZDegBound (E₁ := E₂) (E₂ := E₁) F hPZ₂ hQZ₁)
    have hZ_Padd : P_add.HasZDegBound (e₁.cZBound + e₂.cZBound) 2 := by
      intro idx; refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simpa [P_add, DiagCircuit.addCirc, Fin.append_left] using hZ_pq1 i
      · simpa [P_add, DiagCircuit.addCirc, Fin.append_right] using hZ_pq2 j
    have hZ_Qadd := DiagCircuit.mulCirc_hasZDegBound (E₁ := E₁) (E₂ := E₂) F hQZ₁ hQZ₂
    let K := N - max e₁.derivDepth e₂.derivDepth
    have hMP₁' := hModMono (K₁ := K) (by dsimp only [K]; omega) hMP₁
    have hMQ₁' := hModMono (K₁ := K) (by dsimp only [K]; omega) hMQ₁
    have hMP₂' := hModMono (K₁ := K) (by dsimp only [K]; omega) hMP₂
    have hMQ₂' := hModMono (K₁ := K) (by dsimp only [K]; omega) hMQ₂
    refine ⟨_, _, P_add, Q_add, L₁ * L₂, cL₁ * cL₂, A₁ * A₂, ?_, ?_, ?_, hM_qq, hZ_Padd, hZ_Qadd,
      (by rw [← Polynomial.constantCoeff_apply, map_mul, Polynomial.constantCoeff_apply,
        Polynomial.constantCoeff_apply]; exact mul_ne_zero hcL₁ hcL₂),
      (by rw [← Polynomial.constantCoeff_apply, map_mul, Polynomial.constantCoeff_apply,
        Polynomial.constantCoeff_apply]; exact mul_ne_zero hA₁ hA₂),
      by rw [heps0_mul, hL0₁, hL0₂, MvPolynomial.C_mul], ?_, ?_⟩
    · dsimp [DLogRatAST.sizeBound]
      have h1 : sP₁ * sQ₂ * (E₁ + E₂ + 1) ≤ e₁.sizeBound N * e₂.sizeBound N * (E₁ + E₂ + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hsP₁ hsQ₂)
      have h2 : sP₂ * sQ₁ * (E₂ + E₁ + 1) ≤ e₁.sizeBound N * e₂.sizeBound N * (E₁ + E₂ + 1) := by
        rw [Nat.add_comm E₂ E₁, Nat.mul_comm (e₁.sizeBound N)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hsP₂ hsQ₁)
      calc
        sP₁ * sQ₂ * (E₁ + E₂ + 1) + sP₂ * sQ₁ * (E₂ + E₁ + 1)
          ≤ e₁.sizeBound N * e₂.sizeBound N * (E₁ + E₂ + 1) +
              e₁.sizeBound N * e₂.sizeBound N * (E₁ + E₂ + 1) := Nat.add_le_add h1 h2
        _ = 2 * e₁.sizeBound N * e₂.sizeBound N * (E₁ + E₂ + 1) := by ring
    · dsimp [DLogRatAST.sizeBound]
      have h1 : sQ₁ * sQ₂ * (E₁ + E₂ + 1) ≤ e₁.sizeBound N * e₂.sizeBound N * (E₁ + E₂ + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hsQ₁ hsQ₂)
      exact le_trans h1
        (by rw [mul_assoc 2, mul_assoc 2]; exact Nat.le_mul_of_pos_left _ (by decide))
    · refine le_trans ((P₁.mulCirc F E₁ E₂ Q₂).addCirc_spec _).2 (max_le hM_pq1 ?_)
      exact le_trans hM_pq2 (Nat.add_comm E₂ E₁).le
    · change ModZPow K ((L₁ * L₂) * P_add.evalPoly) _
      rw [((P₁.mulCirc F E₁ E₂ Q₂).addCirc_spec _).1, hE_pq1, hE_pq2]
      dsimp [evalExactAST]
      rw [show (L₁ * L₂) * (P₁.evalPoly * Q₂.evalPoly + P₂.evalPoly * Q₁.evalPoly) =
            (L₁ * P₁.evalPoly) * (L₂ * Q₂.evalPoly) +
              (L₂ * P₂.evalPoly) * (L₁ * Q₁.evalPoly) by ring,
          Polynomial.C_mul, MvPolynomial.C_mul,
          show MvPolynomial.C (Polynomial.C A₁) * MvPolynomial.C (Polynomial.C A₂) *
              ((evalExactAST e₁).1 * (evalExactAST e₂).2 +
                (evalExactAST e₂).1 * (evalExactAST e₁).2) =
            (MvPolynomial.C (Polynomial.C A₁) * (evalExactAST e₁).1) *
              (MvPolynomial.C (Polynomial.C A₂) * (evalExactAST e₂).2) +
            (MvPolynomial.C (Polynomial.C A₂) * (evalExactAST e₂).1) *
              (MvPolynomial.C (Polynomial.C A₁) * (evalExactAST e₁).2) by ring]
      exact (hModOps ((hModOps hMP₁' hMQ₂').2.2) ((hModOps hMP₂' hMQ₁').2.2)).1
    · change ModZPow K ((L₁ * L₂) * Q_add.evalPoly) _
      rw [hE_qq]
      dsimp [evalExactAST]
      rw [show (L₁ * L₂) * (Q₁.evalPoly * Q₂.evalPoly) =
            (L₁ * Q₁.evalPoly) * (L₂ * Q₂.evalPoly) by ring,
          Polynomial.C_mul, MvPolynomial.C_mul,
          show MvPolynomial.C (Polynomial.C A₁) * MvPolynomial.C (Polynomial.C A₂) *
              ((evalExactAST e₁).2 * (evalExactAST e₂).2) =
            (MvPolynomial.C (Polynomial.C A₁) * (evalExactAST e₁).2) *
              (MvPolynomial.C (Polynomial.C A₂) * (evalExactAST e₂).2) by ring]
      exact (hModOps hMQ₁' hMQ₂').2.2
  | mul e₁ e₂ ih₁ ih₂ =>
    dsimp [DLogRatAST.derivDepth] at hN
    rcases ih₁ he.1 (by omega) with
      ⟨sP₁, sQ₁, P₁, Q₁, L₁, cL₁, A₁, hsP₁, hsQ₁, hPM₁, hQM₁, hPZ₁, hQZ₁, hcL₁, hA₁, hL0₁,
        hMP₁, hMQ₁⟩
    rcases ih₂ he.2 (by omega) with
      ⟨sP₂, sQ₂, P₂, Q₂, L₂, cL₂, A₂, hsP₂, hsQ₂, hPM₂, hQM₂, hPZ₂, hQZ₂, hcL₂, hA₂, hL0₂,
        hMP₂, hMQ₂⟩
    let E₁ := e₁.expBound N
    let E₂ := e₂.expBound N
    rcases DiagCircuit.mulCirc_spec F P₁ P₂ hPM₁ hPM₂ with ⟨hE_pp, hM_pp⟩
    rcases DiagCircuit.mulCirc_spec F Q₁ Q₂ hQM₁ hQM₂ with ⟨hE_qq, hM_qq⟩
    let K := N - max e₁.derivDepth e₂.derivDepth
    have hMP₁' := hModMono (K₁ := K) (by dsimp only [K]; omega) hMP₁
    have hMQ₁' := hModMono (K₁ := K) (by dsimp only [K]; omega) hMQ₁
    have hMP₂' := hModMono (K₁ := K) (by dsimp only [K]; omega) hMP₂
    have hMQ₂' := hModMono (K₁ := K) (by dsimp only [K]; omega) hMQ₂
    refine ⟨_, _, P₁.mulCirc F E₁ E₂ P₂, Q₁.mulCirc F E₁ E₂ Q₂, L₁ * L₂, cL₁ * cL₂, A₁ * A₂,
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hsP₁ hsP₂),
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hsQ₁ hsQ₂),
      hM_pp, hM_qq,
      DiagCircuit.mulCirc_hasZDegBound F hPZ₁ hPZ₂,
      DiagCircuit.mulCirc_hasZDegBound F hQZ₁ hQZ₂,
      (by rw [← Polynomial.constantCoeff_apply, map_mul, Polynomial.constantCoeff_apply,
        Polynomial.constantCoeff_apply]; exact mul_ne_zero hcL₁ hcL₂),
      (by rw [← Polynomial.constantCoeff_apply, map_mul, Polynomial.constantCoeff_apply,
        Polynomial.constantCoeff_apply]; exact mul_ne_zero hA₁ hA₂),
      by rw [heps0_mul, hL0₁, hL0₂, MvPolynomial.C_mul], ?_, ?_⟩
    · change ModZPow K _ _
      rw [hE_pp]; dsimp [evalExactAST]
      rw [show (L₁ * L₂) * (P₁.evalPoly * P₂.evalPoly) =
            (L₁ * P₁.evalPoly) * (L₂ * P₂.evalPoly) by ring,
          Polynomial.C_mul, MvPolynomial.C_mul,
          show MvPolynomial.C (Polynomial.C A₁) * MvPolynomial.C (Polynomial.C A₂) *
              ((evalExactAST e₁).1 * (evalExactAST e₂).1) =
            (MvPolynomial.C (Polynomial.C A₁) * (evalExactAST e₁).1) *
              (MvPolynomial.C (Polynomial.C A₂) * (evalExactAST e₂).1) by ring]
      exact (hModOps hMP₁' hMP₂').2.2
    · change ModZPow K _ _
      rw [hE_qq]; dsimp [evalExactAST]
      rw [show (L₁ * L₂) * (Q₁.evalPoly * Q₂.evalPoly) =
            (L₁ * Q₁.evalPoly) * (L₂ * Q₂.evalPoly) by ring,
          Polynomial.C_mul, MvPolynomial.C_mul,
          show MvPolynomial.C (Polynomial.C A₁) * MvPolynomial.C (Polynomial.C A₂) *
              ((evalExactAST e₁).2 * (evalExactAST e₂).2) =
            (MvPolynomial.C (Polynomial.C A₁) * (evalExactAST e₁).2) *
              (MvPolynomial.C (Polynomial.C A₂) * (evalExactAST e₂).2) by ring]
      exact (hModOps hMQ₁' hMQ₂').2.2
  | div e₁ e₂ ih₁ ih₂ =>
    dsimp [DLogRatAST.derivDepth] at hN
    rcases ih₁ he.1 (by omega) with
      ⟨sP₁, sQ₁, P₁, Q₁, L₁, cL₁, A₁, hsP₁, hsQ₁, hPM₁, hQM₁, hPZ₁, hQZ₁, hcL₁, hA₁, hL0₁,
        hMP₁, hMQ₁⟩
    rcases ih₂ he.2 (by omega) with
      ⟨sP₂, sQ₂, P₂, Q₂, L₂, cL₂, A₂, hsP₂, hsQ₂, hPM₂, hQM₂, hPZ₂, hQZ₂, hcL₂, hA₂, hL0₂,
        hMP₂, hMQ₂⟩
    let E₁ := e₁.expBound N
    let E₂ := e₂.expBound N
    rcases DiagCircuit.mulCirc_spec F P₁ Q₂ hPM₁ hQM₂ with ⟨hE_pq, hM_pq⟩
    rcases DiagCircuit.mulCirc_spec F Q₁ P₂ hQM₁ hPM₂ with ⟨hE_qp, hM_qp⟩
    let K := N - max e₁.derivDepth e₂.derivDepth
    have hMP₁' := hModMono (K₁ := K) (by dsimp only [K]; omega) hMP₁
    have hMQ₁' := hModMono (K₁ := K) (by dsimp only [K]; omega) hMQ₁
    have hMP₂' := hModMono (K₁ := K) (by dsimp only [K]; omega) hMP₂
    have hMQ₂' := hModMono (K₁ := K) (by dsimp only [K]; omega) hMQ₂
    refine ⟨_, _, P₁.mulCirc F E₁ E₂ Q₂, Q₁.mulCirc F E₁ E₂ P₂, L₁ * L₂, cL₁ * cL₂, A₁ * A₂,
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hsP₁ hsQ₂),
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hsQ₁ hsP₂),
      hM_pq, hM_qp,
      DiagCircuit.mulCirc_hasZDegBound F hPZ₁ hQZ₂,
      DiagCircuit.mulCirc_hasZDegBound F hQZ₁ hPZ₂,
      (by rw [← Polynomial.constantCoeff_apply, map_mul, Polynomial.constantCoeff_apply,
        Polynomial.constantCoeff_apply]; exact mul_ne_zero hcL₁ hcL₂),
      (by rw [← Polynomial.constantCoeff_apply, map_mul, Polynomial.constantCoeff_apply,
        Polynomial.constantCoeff_apply]; exact mul_ne_zero hA₁ hA₂),
      by rw [heps0_mul, hL0₁, hL0₂, MvPolynomial.C_mul], ?_, ?_⟩
    · change ModZPow K _ _
      rw [hE_pq]; dsimp [evalExactAST]
      rw [show (L₁ * L₂) * (P₁.evalPoly * Q₂.evalPoly) =
            (L₁ * P₁.evalPoly) * (L₂ * Q₂.evalPoly) by ring,
          Polynomial.C_mul, MvPolynomial.C_mul,
          show MvPolynomial.C (Polynomial.C A₁) * MvPolynomial.C (Polynomial.C A₂) *
              ((evalExactAST e₁).1 * (evalExactAST e₂).2) =
            (MvPolynomial.C (Polynomial.C A₁) * (evalExactAST e₁).1) *
              (MvPolynomial.C (Polynomial.C A₂) * (evalExactAST e₂).2) by ring]
      exact (hModOps hMP₁' hMQ₂').2.2
    · change ModZPow K _ _
      rw [hE_qp]; dsimp [evalExactAST]
      rw [show (L₁ * L₂) * (Q₁.evalPoly * P₂.evalPoly) =
            (L₁ * Q₁.evalPoly) * (L₂ * P₂.evalPoly) by ring,
          Polynomial.C_mul, MvPolynomial.C_mul,
          show MvPolynomial.C (Polynomial.C A₁) * MvPolynomial.C (Polynomial.C A₂) *
              ((evalExactAST e₁).2 * (evalExactAST e₂).1) =
            (MvPolynomial.C (Polynomial.C A₁) * (evalExactAST e₁).2) *
              (MvPolynomial.C (Polynomial.C A₂) * (evalExactAST e₂).1) by ring]
      exact (hModOps hMQ₁' hMP₂').2.2
  | deriv dir e₁ ih₁ =>
    dsimp [DLogRatAST.derivDepth] at hN
    rcases ih₁ he (by omega) with
      ⟨sP₁, sQ₁, P₁, Q₁, L₁, cL₁, A₁, hsP₁, hsQ₁, hPM₁, hQM₁, hPZ₁, hQZ₁, hcL₁, hA₁, hL0₁,
        hMP₁, hMQ₁⟩
    let E₁ := e₁.expBound N
    have hDerivCirc : ∀ {s₀ : ℕ} (D₀ : DiagCircuit (Polynomial (Polynomial F)) r s₀),
        s₀ ≤ e₁.sizeBound N → D₀.maxExp ≤ E₁ → D₀.HasZDegBound e₁.cZBound 2 →
        ∃ (sd : ℕ) (dD₀ : DiagCircuit (Polynomial (Polynomial F)) r sd),
          sd ≤ e₁.sizeBound N * (E₁ + 2) ∧
          dD₀.evalPoly = applyDerivDir dir D₀.evalPoly ∧
          dD₀.maxExp ≤ E₁ ∧
          dD₀.HasZDegBound (e₁.cZBound + 2) 2 := by
      intro s₀ D₀ hs₀ hM₀ hZ₀
      cases dir with
      | y v =>
        let D_z_dummy : DiagCircuit (Polynomial (Polynomial (Polynomial F))) r s₀ :=
          { terms := fun _ =>
              { coeff := 0, exp := 0, base := { constCoeff := 0, linCoeff := fun _ => 0 } } }
        let D_any_dummy : DiagCircuit (Polynomial F) r s₀ :=
          { terms := fun _ =>
              { coeff := 0, exp := 0, base := { constCoeff := 0, linCoeff := fun _ => 0 } } }
        rcases (DiagCircuit.deriv_spec (C_z := 0) (B_z := 0) F D₀ D_z_dummy
          (by simp [D_z_dummy, DiagCircuit.maxExp] : D_z_dummy.maxExp ≤ 0)).1 v with
            ⟨hyE, hyM, _⟩
        rcases (DiagCircuit.deriv_spec F D_any_dummy D₀ hM₀).1 v with ⟨_, _, hyZ⟩
        refine ⟨s₀, D₀.derivY v, ?_, hyE, le_trans hyM hM₀, hyZ hZ₀⟩
        calc
          s₀ = s₀ * 1 := (Nat.mul_one _).symm
          _ ≤ e₁.sizeBound N * (E₁ + 2) := Nat.mul_le_mul hs₀ (by omega)
      | z =>
        let D_any_r : DiagCircuit (Polynomial F) r s₀ :=
          { terms := fun _ =>
              { coeff := 0, exp := 0, base := { constCoeff := 0, linCoeff := fun _ => 0 } } }
        rcases (DiagCircuit.deriv_spec F D_any_r D₀ hM₀).2 with ⟨hzE, hzM, hzZ⟩
        exact ⟨s₀ * (E₁ + 2), D₀.derivZ F E₁, Nat.mul_le_mul_right _ hs₀,
          hzE, hzM, hZMono (Nat.le_add_right _ 2) (hzZ hZ₀)⟩
    rcases hDerivCirc P₁ hsP₁ hPM₁ hPZ₁ with ⟨sdP, dP₁, hsdP, hdPE, hdPM, hdPZ⟩
    rcases hDerivCirc Q₁ hsQ₁ hQM₁ hQZ₁ with ⟨sdQ, dQ₁, hsdQ, hdQE, hdQM, hdQZ⟩
    let P_der := (dP₁.mulCirc F E₁ E₁ Q₁).subCirc (P₁.mulCirc F E₁ E₁ dQ₁)
    let Q_der := Q₁.mulCirc F E₁ E₁ Q₁
    rcases DiagCircuit.mulCirc_spec F dP₁ Q₁ hdPM hQM₁ with ⟨hE_dpq, hM_dpq⟩
    rcases DiagCircuit.mulCirc_spec F P₁ dQ₁ hPM₁ hdQM with ⟨hE_pdq, hM_pdq⟩
    rcases DiagCircuit.mulCirc_spec F Q₁ Q₁ hQM₁ hQM₁ with ⟨hE_qq, hM_qq⟩
    have hZ_dpq : (dP₁.mulCirc F E₁ E₁ Q₁).HasZDegBound (2 * e₁.cZBound + 2) 2 :=
      hZMono (by omega) (DiagCircuit.mulCirc_hasZDegBound F hdPZ hQZ₁)
    have hZ_pdq : (P₁.mulCirc F E₁ E₁ dQ₁).HasZDegBound (2 * e₁.cZBound + 2) 2 :=
      hZMono (by omega) (DiagCircuit.mulCirc_hasZDegBound F hPZ₁ hdQZ)
    have hZ_Pder : P_der.HasZDegBound (2 * e₁.cZBound + 2) 2 := by
      intro idx; refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simpa [P_der, DiagCircuit.subCirc, DiagCircuit.addCirc, Fin.append_left] using hZ_dpq i
      · rcases hZ_pdq j with ⟨hc, hbc, hbl⟩
        simp only [P_der, DiagCircuit.subCirc, DiagCircuit.addCirc, Fin.append_right,
          DiagCircuit.scaleScalar]
        exact ⟨le_trans Polynomial.natDegree_mul_le (by simpa using hc), hbc, hbl⟩
    have hZ_Qder : Q_der.HasZDegBound (2 * e₁.cZBound + 2) 2 :=
      hZMono (by omega) (DiagCircuit.mulCirc_hasZDegBound F hQZ₁ hQZ₁)
    rcases applyDerivDir_rules (F := F) (r := r) dir with ⟨hdC, _, _, hdMul, _, _, hdMod⟩
    let K := N - (e₁.derivDepth + 1)
    have hK_succ : K + 1 = N - e₁.derivDepth := by dsimp [K]; omega
    rw [← hK_succ] at hMP₁ hMQ₁
    have hdMP₁ := hdMod hMP₁
    have hdMQ₁ := hdMod hMQ₁
    have hdA_mul : ∀ Z : YZPoly F r,
        applyDerivDir dir (MvPolynomial.C (Polynomial.C A₁) * Z) =
          MvPolynomial.C (Polynomial.C A₁) * applyDerivDir dir Z := by
      intro Z; rw [hdMul, hdC, zero_mul, zero_add]
    rw [hdA_mul] at hdMP₁ hdMQ₁
    have hMP₁' := hModMono (Nat.le_succ K) hMP₁
    have hMQ₁' := hModMono (Nat.le_succ K) hMQ₁
    refine ⟨_, _, P_der, Q_der, L₁ * L₁, cL₁ * cL₁, A₁ * A₁, ?_, ?_, ?_,
      by dsimp [DLogRatAST.expBound]; rw [two_mul]; exact hM_qq, hZ_Pder, hZ_Qder,
      (by rw [← Polynomial.constantCoeff_apply, map_mul, Polynomial.constantCoeff_apply]
          exact mul_ne_zero hcL₁ hcL₁),
      (by rw [← Polynomial.constantCoeff_apply, map_mul, Polynomial.constantCoeff_apply]
          exact mul_ne_zero hA₁ hA₁),
      by rw [heps0_mul, hL0₁, MvPolynomial.C_mul], ?_, ?_⟩
    · dsimp [DLogRatAST.sizeBound]
      have h1 : sdP * sQ₁ * (E₁ + E₁ + 1) ≤
          (e₁.sizeBound N * (E₁ + 2)) * e₁.sizeBound N * (2 * E₁ + 1) := by
        rw [← two_mul]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hsdP hsQ₁)
      have h2 : sP₁ * sdQ * (E₁ + E₁ + 1) ≤
          e₁.sizeBound N * (e₁.sizeBound N * (E₁ + 2)) * (2 * E₁ + 1) := by
        rw [← two_mul]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hsP₁ hsdQ)
      calc
        sdP * sQ₁ * (E₁ + E₁ + 1) + sP₁ * sdQ * (E₁ + E₁ + 1)
          ≤ (e₁.sizeBound N * (E₁ + 2)) * e₁.sizeBound N * (2 * E₁ + 1) +
              e₁.sizeBound N * (e₁.sizeBound N * (E₁ + 2)) * (2 * E₁ + 1) :=
            Nat.add_le_add h1 h2
        _ = 2 * (e₁.sizeBound N) ^ 2 * (E₁ + 2) * (2 * E₁ + 1) := by ring
    · dsimp [DLogRatAST.sizeBound]
      have h1 : sQ₁ * sQ₁ * (E₁ + E₁ + 1) ≤ e₁.sizeBound N * e₁.sizeBound N * (2 * E₁ + 1) := by
        rw [← two_mul]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hsQ₁ hsQ₁)
      have h2 : e₁.sizeBound N * e₁.sizeBound N * (2 * E₁ + 1) ≤
          2 * (e₁.sizeBound N) ^ 2 * (E₁ + 2) * (2 * E₁ + 1) := by
        refine Nat.mul_le_mul_right _ ?_
        calc
          e₁.sizeBound N * e₁.sizeBound N
            = (e₁.sizeBound N) ^ 2 * 1 := by ring
          _ ≤ (e₁.sizeBound N) ^ 2 * (2 * (E₁ + 2)) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * (e₁.sizeBound N) ^ 2 * (E₁ + 2) := by ring
      exact le_trans h1 h2
    · dsimp [DLogRatAST.expBound]; rw [two_mul]
      exact le_trans ((dP₁.mulCirc F E₁ E₁ Q₁).subCirc_spec _).2 (max_le hM_dpq hM_pdq)
    · change ModZPow K ((L₁ * L₁) * P_der.evalPoly) _
      rw [((dP₁.mulCirc F E₁ E₁ Q₁).subCirc_spec _).1, hE_dpq, hE_pdq, hdPE, hdQE]
      dsimp [evalExactAST]
      have hCancelL : (L₁ * L₁) *
          (applyDerivDir dir P₁.evalPoly * Q₁.evalPoly -
            P₁.evalPoly * applyDerivDir dir Q₁.evalPoly) =
          applyDerivDir dir (L₁ * P₁.evalPoly) * (L₁ * Q₁.evalPoly) -
            (L₁ * P₁.evalPoly) * applyDerivDir dir (L₁ * Q₁.evalPoly) := by
        rw [hdMul L₁ P₁.evalPoly, hdMul L₁ Q₁.evalPoly]
        ring
      rw [hCancelL, Polynomial.C_mul, MvPolynomial.C_mul,
        show MvPolynomial.C (Polynomial.C A₁) * MvPolynomial.C (Polynomial.C A₁) *
            (applyDerivDir dir (evalExactAST e₁).1 * (evalExactAST e₁).2 -
              (evalExactAST e₁).1 * applyDerivDir dir (evalExactAST e₁).2) =
          (MvPolynomial.C (Polynomial.C A₁) * applyDerivDir dir (evalExactAST e₁).1) *
            (MvPolynomial.C (Polynomial.C A₁) * (evalExactAST e₁).2) -
          (MvPolynomial.C (Polynomial.C A₁) * (evalExactAST e₁).1) *
            (MvPolynomial.C (Polynomial.C A₁) * applyDerivDir dir (evalExactAST e₁).2) by ring]
      exact (hModOps ((hModOps hdMP₁ hMQ₁').2.2) ((hModOps hMP₁' hdMQ₁).2.2)).2.1
    · change ModZPow K ((L₁ * L₁) * Q_der.evalPoly) _
      rw [hE_qq]; dsimp [evalExactAST]
      rw [show (L₁ * L₁) * (Q₁.evalPoly * Q₁.evalPoly) =
            (L₁ * Q₁.evalPoly) * (L₁ * Q₁.evalPoly) by ring,
          Polynomial.C_mul, MvPolynomial.C_mul,
          show MvPolynomial.C (Polynomial.C A₁) * MvPolynomial.C (Polynomial.C A₁) *
              ((evalExactAST e₁).2 * (evalExactAST e₁).2) =
            (MvPolynomial.C (Polynomial.C A₁) * (evalExactAST e₁).2) *
              (MvPolynomial.C (Polynomial.C A₁) * (evalExactAST e₁).2) by ring]
      exact (hModOps hMQ₁' hMQ₁').2.2

/-! ## 4. Characteristic-Zero Quotient-Derivative Constant Criterion -/

/-- **Characteristic-Zero Multivariate Quotient-Derivative Constant Criterion**:
Over any characteristic-zero field `F`, if two nonzero polynomials `P, Q : MvPolynomial (Fin r) F`
satisfy `MvPolynomial.pderiv v P * Q - P * MvPolynomial.pderiv v Q = 0` for every `v : Fin r`,
then `P = MvPolynomial.C c * Q` for a nonzero scalar `c : F`. -/
theorem mv_pderiv_quotient_zero_imp_const_mul {F : Type*} [Field F] [CharZero F] {r : ℕ}
    {P Q : MvPolynomial (Fin r) F} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hDeriv0 : ∀ v : Fin r,
      MvPolynomial.pderiv v P * Q - P * MvPolynomial.pderiv v Q = 0) :
    ∃ c : F, c ≠ 0 ∧ P = MvPolynomial.C c * Q := by
  classical
  let D := P.totalDegree + Q.totalDegree + 2
  have hBoundDeg : ∀ {R : MvPolynomial (Fin r) F}, R.totalDegree < D →
      ∀ α ∈ R.support, ∀ i : Fin r, α i < D := by
    intro R hR α hα i
    have hi_le : α i ≤ exponentWeight α := by
      unfold exponentWeight
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact lt_of_le_of_lt (le_trans hi_le (exponentWeight_le_totalDegree hα)) hR
  have hLeadEq : ∀ {A B : MvPolynomial (Fin r) F},
      A ≠ 0 → B ≠ 0 → A.totalDegree < D → B.totalDegree < D →
      (∀ v : Fin r, MvPolynomial.pderiv v A * B = A * MvPolynomial.pderiv v B) →
      ∃ α_max ∈ A.support, α_max ∈ B.support ∧
        ∀ α ∈ A.support, kroneckerWeight D α ≤ kroneckerWeight D α_max := by
    intro A B hA hB hAD hBD hEqAB
    have hAsupp : A.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro he; apply hA; ext α
      by_contra hc
      have hmem := MvPolynomial.mem_support_iff.mpr (by simpa using hc)
      rw [he] at hmem; exact Finset.notMem_empty _ hmem
    have hBsupp : B.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro he; apply hB; ext α
      by_contra hc
      have hmem := MvPolynomial.mem_support_iff.mpr (by simpa using hc)
      rw [he] at hmem; exact Finset.notMem_empty _ hmem
    obtain ⟨α_A, hαA_mem, hαA_max⟩ :=
      Finset.exists_max_image A.support (kroneckerWeight D) hAsupp
    obtain ⟨β_B, hβB_mem, hβB_max⟩ :=
      Finset.exists_max_image B.support (kroneckerWeight D) hBsupp
    have hStrictA : ∀ α ∈ A.support, α ≠ α_A → kroneckerWeight D α < kroneckerWeight D α_A := by
      intro α hα hne
      have hle := hαA_max α hα
      have hne_w : kroneckerWeight D α ≠ kroneckerWeight D α_A := fun hw =>
        hne (kroneckerWeight_injective_on_bounded D
          (hBoundDeg hAD α hα) (hBoundDeg hAD α_A hαA_mem) hw)
      omega
    have hStrictB : ∀ β ∈ B.support, β ≠ β_B → kroneckerWeight D β < kroneckerWeight D β_B := by
      intro β hβ hne
      have hle := hβB_max β hβ
      have hne_w : kroneckerWeight D β ≠ kroneckerWeight D β_B := fun hw =>
        hne (kroneckerWeight_injective_on_bounded D
          (hBoundDeg hBD β hβ) (hBoundDeg hBD β_B hβB_mem) hw)
      omega
    have hEqExp : α_A = β_B := by
      ext v
      by_cases hBoth0 : α_A v = 0 ∧ β_B v = 0
      · omega
      have hPosSum : 1 ≤ α_A v + β_B v := by omega
      let e_v : Fin r →₀ ℕ := Finsupp.single v 1
      let γ : Fin r →₀ ℕ := (α_A + β_B) - e_v
      have hγ_add : γ + e_v = α_A + β_B := by
        ext u
        simp only [Finsupp.add_apply, γ, Finsupp.tsub_apply, e_v]
        by_cases huv : u = v
        · subst huv; simp only [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne huv]; omega
      have hCoeffPDeriv : ∀ {U V : MvPolynomial (Fin r) F} {α_U β_V : Fin r →₀ ℕ},
          α_U ∈ U.support → β_V ∈ V.support →
          (∀ α ∈ U.support, α ≠ α_U → kroneckerWeight D α < kroneckerWeight D α_U) →
          (∀ β ∈ V.support, β ≠ β_V → kroneckerWeight D β < kroneckerWeight D β_V) →
          α_U + β_V = γ + e_v →
          (MvPolynomial.pderiv v U * V).coeff γ =
            (α_U v : F) * U.coeff α_U * V.coeff β_V := by
        intro U V α_U β_V hαU hβV hSU hSV hSumUV
        rw [MvPolynomial.coeff_mul]
        have hUnique : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal γ,
            (MvPolynomial.pderiv v U).coeff p.1 * V.coeff p.2 ≠ 0 →
            p.1 + e_v = α_U ∧ p.2 = β_V := by
          intro ⟨p₁, p₂⟩ hp hnz
          have hp_eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          rw [MvPolynomial.coeff_pderiv] at hnz
          have hcU : U.coeff (p₁ + e_v) ≠ 0 := by
            intro h0; simp [e_v, h0] at hnz
          have hcV : V.coeff p₂ ≠ 0 := right_ne_zero_of_mul hnz
          have hmU := MvPolynomial.mem_support_iff.mpr hcU
          have hmV := MvPolynomial.mem_support_iff.mpr hcV
          have hAddEq : (p₁ + e_v) + p₂ = α_U + β_V := by
            rw [add_right_comm p₁ e_v p₂, hp_eq, hSumUV]
          have hwEq : kroneckerWeight D (p₁ + e_v) + kroneckerWeight D p₂ =
              kroneckerWeight D α_U + kroneckerWeight D β_V := by
            rw [← kroneckerWeight_add, ← kroneckerWeight_add, hAddEq]
          by_contra hNotBoth
          rcases not_and_or.mp hNotBoth with hne1 | hne2
          · have hlt1 := hSU _ hmU hne1
            have hle2 : kroneckerWeight D p₂ ≤ kroneckerWeight D β_V := by
              by_cases h2 : p₂ = β_V
              · subst h2; exact le_rfl
              · exact Nat.le_of_lt (hSV _ hmV h2)
            omega
          · push Not at hne2
            have hlt2 := hSV _ hmV hne2
            have hle1 : kroneckerWeight D (p₁ + e_v) ≤ kroneckerWeight D α_U := by
              by_cases h1 : p₁ + e_v = α_U
              · rw [h1]
              · exact Nat.le_of_lt (hSU _ hmU h1)
            omega
        by_cases hαv : α_U v = 0
        · rw [Finset.sum_eq_zero, hαv, Nat.cast_zero, zero_mul, zero_mul]
          intro p hp
          by_contra hnz
          rcases hUnique p hp hnz with ⟨heq1, _⟩
          have hv1 := congrArg (fun f : Fin r →₀ ℕ => f v) heq1
          simp [e_v, hαv] at hv1
        · let p₀ : (Fin r →₀ ℕ) × (Fin r →₀ ℕ) := (α_U - e_v, β_V)
          have hp₀_add : (α_U - e_v) + e_v = α_U := by
            ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, e_v]
            by_cases huv : u = v
            · subst huv; simp only [Finsupp.single_eq_same]; omega
            · rw [Finsupp.single_eq_of_ne huv]; omega
          have hp₀_mem : p₀ ∈ Finset.HasAntidiagonal.antidiagonal γ := by
            rw [Finset.HasAntidiagonal.mem_antidiagonal]; dsimp [p₀]
            ext u
            have h1 := congrArg (fun f : Fin r →₀ ℕ => f u) hSumUV
            have h2 := congrArg (fun f : Fin r →₀ ℕ => f u) hp₀_add
            simp only [Finsupp.add_apply] at h1 h2 ⊢
            omega
          rw [Finset.sum_eq_single p₀]
          · dsimp [p₀]
            rw [MvPolynomial.coeff_pderiv, hp₀_add, Finsupp.tsub_apply]
            have hv_sub : ((α_U v - e_v v : ℕ) : F) + 1 = (α_U v : F) := by
              have h1 : (α_U v - e_v v) + 1 = α_U v := by simp [e_v]; omega
              exact_mod_cast h1
            rw [hv_sub]
            ring
          · intro p hp hne
            by_contra hnz
            rcases hUnique p hp hnz with ⟨heq1, heq2⟩
            apply hne
            rcases p with ⟨p₁, p₂⟩
            dsimp [p₀] at heq1 heq2 ⊢
            subst heq2
            have hp₁_eq : p₁ = α_U - e_v := by
              ext u
              have hu := congrArg (fun f : Fin r →₀ ℕ => f u) heq1
              simp only [Finsupp.add_apply, Finsupp.tsub_apply] at hu ⊢
              omega
            rw [hp₁_eq]
          · intro hnot; exact absurd hp₀_mem hnot
      have hLHS := hCoeffPDeriv hαA_mem hβB_mem hStrictA hStrictB hγ_add.symm
      have hRHS := hCoeffPDeriv hβB_mem hαA_mem hStrictB hStrictA
        (by rw [add_comm β_B α_A, hγ_add])
      have hEqCoeff := congrArg (fun q : MvPolynomial (Fin r) F => q.coeff γ) (hEqAB v)
      rw [mul_comm A (MvPolynomial.pderiv v B)] at hEqCoeff
      rw [hLHS, hRHS] at hEqCoeff
      have hcA_ne : A.coeff α_A ≠ 0 := MvPolynomial.mem_support_iff.mp hαA_mem
      have hcB_ne : B.coeff β_B ≠ 0 := MvPolynomial.mem_support_iff.mp hβB_mem
      have hprod_ne : A.coeff α_A * B.coeff β_B ≠ 0 := mul_ne_zero hcA_ne hcB_ne
      have hCastEq : (α_A v : F) = (β_B v : F) := by
        apply mul_right_cancel₀ hprod_ne
        calc
          (α_A v : F) * (A.coeff α_A * B.coeff β_B)
            = (α_A v : F) * A.coeff α_A * B.coeff β_B := by ring
          _ = (β_B v : F) * B.coeff β_B * A.coeff α_A := hEqCoeff
          _ = (β_B v : F) * (A.coeff α_A * B.coeff β_B) := by ring
      exact Nat.cast_injective hCastEq
    exact ⟨α_A, hαA_mem, hEqExp ▸ hβB_mem, hαA_max⟩
  have hEqPQ : ∀ v : Fin r, MvPolynomial.pderiv v P * Q = P * MvPolynomial.pderiv v Q :=
    fun v => sub_eq_zero.mp (hDeriv0 v)
  have hEqQP : ∀ v : Fin r, MvPolynomial.pderiv v Q * P = Q * MvPolynomial.pderiv v P := by
    intro v; rw [mul_comm (MvPolynomial.pderiv v Q) P, ← hEqPQ v, mul_comm]
  obtain ⟨α_max, hαQ, hαP, hαQ_max⟩ :=
    hLeadEq hQ hP (by dsimp [D]; omega) (by dsimp [D]; omega) hEqQP
  have hcP : P.coeff α_max ≠ 0 := MvPolynomial.mem_support_iff.mp hαP
  have hcQ : Q.coeff α_max ≠ 0 := MvPolynomial.mem_support_iff.mp hαQ
  let c : F := P.coeff α_max * (Q.coeff α_max)⁻¹
  have hc_ne : c ≠ 0 := mul_ne_zero hcP (inv_ne_zero hcQ)
  refine ⟨c, hc_ne, ?_⟩
  let R := P - MvPolynomial.C c * Q
  suffices hR0 : R = 0 by exact sub_eq_zero.mp hR0
  by_contra hR_ne
  have hRD : R.totalDegree < D := by
    have h1 : R.totalDegree ≤ max P.totalDegree (MvPolynomial.C c * Q).totalDegree :=
      MvPolynomial.totalDegree_sub _ _
    have h2 : (MvPolynomial.C c * Q).totalDegree ≤ Q.totalDegree := by
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
    have hmax : max P.totalDegree (MvPolynomial.C c * Q).totalDegree ≤
        max P.totalDegree Q.totalDegree :=
      max_le_max le_rfl h2
    dsimp [D]; omega
  have hEqQR : ∀ v : Fin r, MvPolynomial.pderiv v Q * R = Q * MvPolynomial.pderiv v R := by
    intro v
    dsimp [R]
    rw [map_sub, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
      mul_sub, mul_sub, hEqQP v]
    ring
  obtain ⟨α_Q', hαQ'_Q, hαQ'_R, hαQ'_max⟩ :=
    hLeadEq hQ hR_ne (by dsimp [D]; omega) hRD hEqQR
  have hw_eq : kroneckerWeight D α_Q' = kroneckerWeight D α_max :=
    le_antisymm (hαQ_max α_Q' hαQ'_Q) (hαQ'_max α_max hαQ)
  have hα_eq : α_Q' = α_max :=
    kroneckerWeight_injective_on_bounded D
      (hBoundDeg (by dsimp [D]; omega) α_Q' hαQ'_Q)
      (hBoundDeg (by dsimp [D]; omega) α_max hαQ) hw_eq
  rw [hα_eq] at hαQ'_R
  have hcR : R.coeff α_max ≠ 0 := MvPolynomial.mem_support_iff.mp hαQ'_R
  apply hcR
  dsimp [R, c]
  rw [MvPolynomial.coeff_C_mul, mul_assoc, inv_mul_cancel₀ hcQ, mul_one, sub_self]

end Cslib.Circuits.Arithmetic.BorderDepthThree
