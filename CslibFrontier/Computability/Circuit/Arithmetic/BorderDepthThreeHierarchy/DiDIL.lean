/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDepthThreeHierarchy.DiDIL.AST
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructive divide-and-derive inductive linearization for border depth-three circuits

This module implements constructive divide-and-derive inductive linearization, reducing a top
fan-in `k` border depth-three (`Σ^{[k]}ΠΣ`) circuit for the `(k + 1)`-block degree-`d`
sum-of-products polynomial `sumProdPoly F (k + 1) d` to an exact ratio identity
`(∏ w ∈ S_final, X w) * Q_lim = P_lim` with `|S_final| ≥ d + 1 - k` and `P_lim, Q_lim` in
`HasBorderDiag` of bounded size and exponent:

* `multilinear_borderDiag_deriv_step`: single quotient-derivative step on a multilinear monomial
  times a border diagonal polynomial, either yielding a constant ratio or decreasing the
  multilinear support by at most `1`.
* `crossSum` and `crossSum_and_leibniz_rules`: cleared-denominator sums and the universal
  Leibniz quotient-sum identity.
* `mvZOrder_mul_and_quotient_deriv` and `yzEpsOrder_mul_and_unique`: product additivity and
  leading-term formulas for `mvZOrder` and `yzEpsOrder`.
* `GenGate`, `nextGenGate`, `genGate_extract_lead_hasBorderDiag`, and `nextGenGate_step_valid`:
  generalized summand gates, the divide-and-derive transition combinator, and step invariants.
* `didil_step_pivot_and_deriv`, `didil_inductive_loop`, and `didil_border_reduction`: full
  pivot-elimination induction producing the final multilinear border-diagonal ratio identity.

## Main definitions

* `Cslib.Circuits.Arithmetic.BorderDepthThree.crossSum`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.GenGate`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.nextGenGate`

## Main results

* `Cslib.Circuits.Arithmetic.BorderDepthThree.multilinear_borderDiag_deriv_step`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.crossSum_and_leibniz_rules`
* `Cslib.Circuits.Arithmetic.BorderDepthThree.didil_border_reduction`
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.BorderDepthThree

/-! ## 1. Quotient-Derivative Step, Cleared-Denominator Sums, and Valuation Rules -/

/-- **Multilinear Monomial Times `HasBorderDiag` Quotient-Derivative Step**:
Given `S : Finset (Fin r)` and nonzero `A, B : MvPolynomial (Fin r) F` in `HasBorderDiag`,
either `(∏ w ∈ S, X w) * A = C c * B` for a nonzero scalar `c : F`, or there exist `v : Fin r`
and `S' ⊆ S` (`S.card ≤ S'.card + 1`) such that the quotient-derivative numerator
`pderiv v ((∏ w ∈ S, X w) * A) * B - ((∏ w ∈ S, X w) * A) * pderiv v B` is nonzero and factors
as `(∏ w ∈ S', X w) * A'` with `A' ∈ HasBorderDiag`. -/
theorem multilinear_borderDiag_deriv_step {F : Type*} [Field F] [CharZero F]
    {r sA sB EA EB : ℕ} (S : Finset (Fin r))
    {A B : MvPolynomial (Fin r) F} (hA : A ≠ 0) (hB : B ≠ 0)
    (hbA : HasBorderDiag F r sA EA A) (hbB : HasBorderDiag F r sB EB B) :
    (∃ c : F, c ≠ 0 ∧ (∏ w ∈ S, MvPolynomial.X w) * A = MvPolynomial.C c * B) ∨
    (∃ (v : Fin r) (S' : Finset (Fin r)) (sA' EA' : ℕ) (A' : MvPolynomial (Fin r) F),
      S.card ≤ S'.card + 1 ∧
      A' ≠ 0 ∧
      sA' ≤ 2 * (sA * (EA + 2)) * sB * (EA + EB + 2) ∧
      EA' ≤ EA + EB + 1 ∧
      HasBorderDiag F r sA' EA' A' ∧
      MvPolynomial.pderiv v ((∏ w ∈ S, MvPolynomial.X w) * A) * B -
        ((∏ w ∈ S, MvPolynomial.X w) * A) * MvPolynomial.pderiv v B =
        (∏ w ∈ S', MvPolynomial.X w) * A') := by
  classical
  have hMonNe : ∀ T : Finset (Fin r),
      (∏ w ∈ T, (MvPolynomial.X w : MvPolynomial (Fin r) F)) ≠ 0 := by
    intro T
    have hEqMon : (∏ w ∈ T, (MvPolynomial.X w : MvPolynomial (Fin r) F)) =
        MvPolynomial.monomial (∑ w ∈ T, Finsupp.single w 1) 1 := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert w T hw ih =>
        rw [Finset.prod_insert hw, Finset.sum_insert hw, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hEqMon]
    intro h0
    have hc := congrArg (fun q : MvPolynomial (Fin r) F =>
      q.coeff (∑ w ∈ T, Finsupp.single w 1)) h0
    simp at hc
  have hP_ne : (∏ w ∈ S, MvPolynomial.X w) * A ≠ 0 := mul_ne_zero (hMonNe S) hA
  by_cases hAllZero : ∀ v : Fin r,
      MvPolynomial.pderiv v ((∏ w ∈ S, MvPolynomial.X w) * A) * B -
        ((∏ w ∈ S, MvPolynomial.X w) * A) * MvPolynomial.pderiv v B = 0
  · left
    exact mv_pderiv_quotient_zero_imp_const_mul hP_ne hB hAllZero
  · right
    push Not at hAllZero
    rcases hAllZero with ⟨v, hv_ne⟩
    have hpderiv_notMem : ∀ (T : Finset (Fin r)), v ∉ T →
        MvPolynomial.pderiv v (∏ w ∈ T, (MvPolynomial.X w : MvPolynomial (Fin r) F)) = 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert w T hw ih =>
        intro hvT
        rw [Finset.mem_insert, not_or] at hvT
        rw [Finset.prod_insert hw, Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (Ne.symm hvT.1),
          smul_zero, add_zero, ih hvT.2, smul_zero]
    rcases hasBorderDiag_closure_rules (F := F) (n := r) with ⟨_, hbVar, _, hbAddSub, hbMul, hbPD⟩
    by_cases hvS : v ∈ S
    · let S' := S.erase v
      have hCard : S.card ≤ S'.card + 1 := (Finset.card_erase_add_one hvS).symm.le
      let A_til := MvPolynomial.X v * A
      have hbAtil : HasBorderDiag F r (1 * sA * (1 + EA + 1)) (1 + EA) A_til :=
        hbMul (hbVar v) hbA
      let A' := MvPolynomial.pderiv v A_til * B - A_til * MvPolynomial.pderiv v B
      have hbTerm1 := hbMul (hbPD v hbAtil) hbB
      have hbTerm2 := hbMul hbAtil (hbPD v hbB)
      have hbA' := (hbAddSub hbTerm1 hbTerm2).2
      have hSplitProd : (∏ w ∈ S, MvPolynomial.X w) * A = (∏ w ∈ S', MvPolynomial.X w) * A_til := by
        dsimp [S', A_til]
        rw [← Finset.mul_prod_erase S _ hvS]
        ring
      have hIdent : MvPolynomial.pderiv v ((∏ w ∈ S, MvPolynomial.X w) * A) * B -
          ((∏ w ∈ S, MvPolynomial.X w) * A) * MvPolynomial.pderiv v B =
          (∏ w ∈ S', MvPolynomial.X w) * A' := by
        rw [hSplitProd, Derivation.leibniz, hpderiv_notMem S' (Finset.notMem_erase v S),
          smul_zero, add_zero, smul_eq_mul]
        dsimp [A']
        ring
      have hA'_ne : A' ≠ 0 := by
        intro h0; rw [hIdent, h0, mul_zero] at hv_ne; exact hv_ne rfl
      refine ⟨v, S', _, _, A', hCard, hA'_ne, ?_, ?_, hbA', hIdent⟩
      · exact le_of_eq (by ring)
      · omega
    · let A' := MvPolynomial.pderiv v A * B - A * MvPolynomial.pderiv v B
      have hbTerm1 := hbMul (hbPD v hbA) hbB
      have hbTerm2 := hbMul hbA (hbPD v hbB)
      have hbA' := (hbAddSub hbTerm1 hbTerm2).2
      have hIdent : MvPolynomial.pderiv v ((∏ w ∈ S, MvPolynomial.X w) * A) * B -
          ((∏ w ∈ S, MvPolynomial.X w) * A) * MvPolynomial.pderiv v B =
          (∏ w ∈ S, MvPolynomial.X w) * A' := by
        rw [Derivation.leibniz, hpderiv_notMem S hvS, smul_zero, add_zero, smul_eq_mul]
        dsimp [A']
        ring
      have hA'_ne : A' ≠ 0 := by
        intro h0; rw [hIdent, h0, mul_zero] at hv_ne; exact hv_ne rfl
      refine ⟨v, S, _, _, A', Nat.le_succ _, hA'_ne, ?_, ?_, hbA', hIdent⟩
      · calc
          sA * sB * (EA + EB + 1) + sA * sB * (EA + EB + 1)
            = 2 * sA * sB * (EA + EB + 1) := by ring
          _ ≤ 2 * (sA * (EA + 2)) * sB * (EA + EB + 2) := by
              have h1 : 2 * sA ≤ 2 * (sA * (EA + 2)) :=
                Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right sA (by omega))
              exact Nat.mul_le_mul (Nat.mul_le_mul_right sB h1) (by omega)
      · omega

/-- Cleared-denominator sum `∑ i : Fin m, U i * ∏ j ≠ i, W j` over any commutative semiring. -/
def crossSum {R : Type*} [CommSemiring R] {m : ℕ} (U W : Fin m → R) : R :=
  ∑ i : Fin m, U i * ∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, W j

/-- Pure-ring identities for `crossSum`: `Fin (m + 1)` head-tail split, common-factor scaling,
and the universal Leibniz quotient-sum identity. -/
theorem crossSum_and_leibniz_rules {R : Type*} [CommRing R] :
    (∀ {m : ℕ} (U W : Fin (m + 1) → R),
      crossSum U W = U 0 * (∏ j : Fin m, W j.succ) +
        W 0 * crossSum (fun j => U j.succ) (fun j => W j.succ)) ∧
    (∀ {m : ℕ} (C U W : Fin m → R),
      (∏ i : Fin m, C i * W i) = (∏ i : Fin m, C i) * (∏ i : Fin m, W i) ∧
      crossSum (fun i => C i * U i) (fun i => C i * W i) = (∏ i : Fin m, C i) * crossSum U W) ∧
    (∀ (D : R → R),
      D 1 = 0 →
      (∀ a b, D (a + b) = D a + D b) →
      (∀ a b, D (a * b) = D a * b + a * D b) →
      ∀ {m : ℕ} (X Y : R) (U W : Fin m → R),
        X * (∏ i : Fin m, W i) = Y * ((∏ i : Fin m, W i) + crossSum U W) →
        (D X * Y - X * D Y) * (∏ i : Fin m, W i ^ 2) =
          Y ^ 2 * crossSum (fun i => D (U i) * W i - U i * D (W i)) (fun i => W i ^ 2)) := by
  have hSplit : ∀ {m : ℕ} (U W : Fin (m + 1) → R),
      crossSum U W = U 0 * (∏ j : Fin m, W j.succ) +
        W 0 * crossSum (fun j => U j.succ) (fun j => W j.succ) := by
    intro m U W
    unfold crossSum
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · congr 1
      have her0 :
          (Finset.univ : Finset (Fin (m + 1))).erase 0 = Finset.univ.image Fin.succ := by
        ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
        exact ⟨fun h0 => ⟨x.pred h0, Fin.succ_pred x h0⟩, fun ⟨j, hj⟩ => hj ▸ Fin.succ_ne_zero j⟩
      rw [her0, Finset.prod_image fun _ _ _ _ h => Fin.succ_inj.mp h]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h0mem : (0 : Fin (m + 1)) ∈ (Finset.univ : Finset (Fin (m + 1))).erase j.succ :=
        Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ 0⟩
      rw [← Finset.mul_prod_erase _ _ h0mem]
      have her2 : ((Finset.univ : Finset (Fin (m + 1))).erase j.succ).erase 0 =
          ((Finset.univ : Finset (Fin m)).erase j).image Fin.succ := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
        constructor
        · rintro ⟨hx0, hxj⟩
          refine ⟨x.pred hx0, ?_, Fin.succ_pred x hx0⟩
          intro heq; apply hxj; rw [← heq, Fin.succ_pred x hx0]
        · rintro ⟨u, huj, rfl⟩
          exact ⟨Fin.succ_ne_zero u, fun h => huj (Fin.succ_inj.mp h)⟩
      rw [her2, Finset.prod_image fun _ _ _ _ h => Fin.succ_inj.mp h]
      ring
  refine ⟨hSplit, ?_, ?_⟩
  · intro m C U W
    refine ⟨Finset.prod_mul_distrib, ?_⟩
    unfold crossSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.prod_mul_distrib, ← mul_assoc, mul_right_comm (C i) (U i), mul_assoc,
      Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm (U i)]
  · intro D hD1 hDadd hDmul
    have hD0 : D 0 = 0 := by
      have h := hDadd 0 0; rw [add_zero] at h
      have hsub := congrArg (· - D 0) h; simpa using hsub.symm
    have hCrossLeib : ∀ {m : ℕ} (U W : Fin m → R),
        D (crossSum U W) * (∏ i : Fin m, W i) - crossSum U W * D (∏ i : Fin m, W i) =
          crossSum (fun i => D (U i) * W i - U i * D (W i)) (fun i => W i ^ 2) := by
      intro m
      induction m with
      | zero =>
        intro U W
        simp [crossSum, hD0, hD1]
      | succ m ih =>
        intro U W
        rw [hSplit U W, hSplit (fun i => D (U i) * W i - U i * D (W i)) (fun i => W i ^ 2),
          Fin.prod_univ_succ]
        let P_tl := ∏ j : Fin m, W j.succ
        let S_tl := crossSum (fun j => U j.succ) (fun j => W j.succ)
        have hP2 : (∏ j : Fin m, W j.succ ^ 2) = P_tl ^ 2 := by
          dsimp [P_tl]; rw [← Finset.prod_pow]
        rw [hP2, ← ih (fun j => U j.succ) (fun j => W j.succ)]
        change D (U 0 * P_tl + W 0 * S_tl) * (W 0 * P_tl) -
            (U 0 * P_tl + W 0 * S_tl) * D (W 0 * P_tl) =
          (D (U 0) * W 0 - U 0 * D (W 0)) * P_tl ^ 2 +
            W 0 ^ 2 * (D S_tl * P_tl - S_tl * D P_tl)
        rw [hDadd, hDmul (U 0) P_tl, hDmul (W 0) S_tl, hDmul (W 0) P_tl]
        ring
    intro m X Y U W hXY
    let P := ∏ i : Fin m, W i
    let S := crossSum U W
    have hP_sq : (∏ i : Fin m, W i ^ 2) = P ^ 2 := by dsimp [P]; rw [← Finset.prod_pow]
    rw [hP_sq, ← hCrossLeib U W]
    change (D X * Y - X * D Y) * P ^ 2 = Y ^ 2 * (D S * P - S * D P)
    have hD_XY := congrArg D hXY
    change D (X * P) = D (Y * (P + S)) at hD_XY
    rw [hDmul X P, hDmul Y (P + S), hDadd P S] at hD_XY
    have hIdent : (D X * Y - X * D Y) * P ^ 2 - Y ^ 2 * (D S * P - S * D P) =
        Y * P * ((D X * P + X * D P) - (D Y * (P + S) + Y * (D P + D S))) +
          (D Y * P + Y * D P) * (Y * (P + S) - X * P) := by ring
    have hSub1 : (D X * P + X * D P) - (D Y * (P + S) + Y * (D P + D S)) = 0 :=
      sub_eq_zero.mpr hD_XY
    have hSub2 : Y * (P + S) - X * P = 0 := sub_eq_zero.mpr hXY.symm
    rw [hSub1, hSub2, mul_zero, mul_zero, add_zero] at hIdent
    exact sub_eq_zero.mp hIdent

/-- `mvZOrder` product additivity and quotient-derivative leading `z`-term formulas on
`(F[z])[y]`. -/
theorem mvZOrder_mul_and_quotient_deriv {F : Type*} [Field F] [CharZero F] {r : ℕ} :
    (∀ {P Q : MvPolynomial (Fin r) (Polynomial F)} (_hP : P ≠ 0) (_hQ : Q ≠ 0),
      P * Q ≠ 0 ∧
      mvZOrder (P * Q) = mvZOrder P + mvZOrder Q ∧
      epsCoeff (mvZOrder (P * Q)) (P * Q) =
        epsCoeff (mvZOrder P) P * epsCoeff (mvZOrder Q) Q) ∧
    (∀ {P Q : MvPolynomial (Fin r) (Polynomial F)} (_hP : P ≠ 0) (_hQ : Q ≠ 0),
      mvZOrder P ≠ mvZOrder Q →
      let R := derivZPoly P * Q - P * derivZPoly Q
      R ≠ 0 ∧
      mvZOrder R = mvZOrder P + mvZOrder Q - 1 ∧
      epsCoeff (mvZOrder R) R =
        MvPolynomial.C ((mvZOrder P : F) - (mvZOrder Q : F)) *
          (epsCoeff (mvZOrder P) P * epsCoeff (mvZOrder Q) Q)) ∧
    (∀ (v : Fin r) {P Q : MvPolynomial (Fin r) (Polynomial F)} (_hP : P ≠ 0) (_hQ : Q ≠ 0),
      mvZOrder P = mvZOrder Q →
      MvPolynomial.pderiv v (epsCoeff (mvZOrder P) P) * epsCoeff (mvZOrder Q) Q -
        epsCoeff (mvZOrder P) P * MvPolynomial.pderiv v (epsCoeff (mvZOrder Q) Q) ≠ 0 →
      let R := MvPolynomial.pderiv v P * Q - P * MvPolynomial.pderiv v Q
      R ≠ 0 ∧
      mvZOrder R = 2 * mvZOrder P ∧
      epsCoeff (mvZOrder R) R =
        MvPolynomial.pderiv v (epsCoeff (mvZOrder P) P) * epsCoeff (mvZOrder Q) Q -
          epsCoeff (mvZOrder P) P * MvPolynomial.pderiv v (epsCoeff (mvZOrder Q) Q)) := by
  have hEpsConv : ∀ (A B : MvPolynomial (Fin r) (Polynomial F)) (u : ℕ),
      epsCoeff u (A * B) = ∑ w ∈ Finset.range (u + 1), epsCoeff w A * epsCoeff (u - w) B := by
    intro A B u
    classical
    ext1 α
    rw [coeff_epsCoeff, MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_comm, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [coeff_epsCoeff, coeff_epsCoeff]
  have hCharZOrder : ∀ {R : MvPolynomial (Fin r) (Polynomial F)} {u₀ : ℕ},
      (∀ u < u₀, epsCoeff u R = 0) → epsCoeff u₀ R ≠ 0 →
      R ≠ 0 ∧ mvZOrder R = u₀ := by
    intro R u₀ hVan hNe
    have hR_ne : R ≠ 0 := by intro h0; apply hNe; rw [h0]; simp
    rcases mvZOrder_spec hR_ne with ⟨hOrdVan, hOrdNe, _⟩
    refine ⟨hR_ne, le_antisymm ?_ ?_⟩
    · by_contra hgt; exact hNe (hOrdVan u₀ (Nat.lt_of_not_le hgt))
    · by_contra hlt; exact hOrdNe (hVan (mvZOrder R) (Nat.lt_of_not_le hlt))
  have hMul : ∀ {P Q : MvPolynomial (Fin r) (Polynomial F)} (hP : P ≠ 0) (hQ : Q ≠ 0),
      P * Q ≠ 0 ∧
      mvZOrder (P * Q) = mvZOrder P + mvZOrder Q ∧
      epsCoeff (mvZOrder (P * Q)) (P * Q) =
        epsCoeff (mvZOrder P) P * epsCoeff (mvZOrder Q) Q := by
    intro P Q hP hQ
    rcases mvZOrder_spec hP with ⟨hPV, hPN, _⟩
    rcases mvZOrder_spec hQ with ⟨hQV, hQN, _⟩
    let u₁ := mvZOrder P
    let u₂ := mvZOrder Q
    have hVan : ∀ u < u₁ + u₂, epsCoeff u (P * Q) = 0 := by
      intro u hu; rw [hEpsConv]
      refine Finset.sum_eq_zero fun w hw => ?_
      by_cases hw1 : w < u₁
      · rw [hPV w hw1, zero_mul]
      · have hw2 : u - w < u₂ := by have := Finset.mem_range.mp hw; omega
        rw [hQV (u - w) hw2, mul_zero]
    have hAt : epsCoeff (u₁ + u₂) (P * Q) = epsCoeff u₁ P * epsCoeff u₂ Q := by
      rw [hEpsConv, Finset.sum_eq_single u₁]
      · rw [Nat.add_sub_cancel_left]
      · intro w hw hne
        by_cases hw1 : w < u₁
        · rw [hPV w hw1, zero_mul]
        · have hw2 : u₁ + u₂ - w < u₂ := by have := Finset.mem_range.mp hw; omega
          rw [hQV _ hw2, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hProdNe : epsCoeff (u₁ + u₂) (P * Q) ≠ 0 := by
      rw [hAt]; exact mul_ne_zero hPN hQN
    rcases hCharZOrder hVan hProdNe with ⟨hPQ_ne, hPQ_ord⟩
    exact ⟨hPQ_ne, hPQ_ord, by rw [hPQ_ord, hAt]⟩
  refine ⟨hMul, ?_, ?_⟩
  · intro P Q hP hQ hne_u
    rcases mvZOrder_spec hP with ⟨hPV, hPN, _⟩
    rcases mvZOrder_spec hQ with ⟨hQV, hQN, _⟩
    let u₁ := mvZOrder P
    let u₂ := mvZOrder Q
    have hpos : 1 ≤ u₁ + u₂ := by dsimp [u₁, u₂] at hne_u ⊢; omega
    let u₀ := u₁ + u₂ - 1
    have heps_derivZ : ∀ (A : MvPolynomial (Fin r) (Polynomial F)) (w : ℕ),
        epsCoeff w (derivZPoly A) = MvPolynomial.C ((w + 1 : ℕ) : F) * epsCoeff (w + 1) A := by
      intro A w; ext1 α
      rw [coeff_epsCoeff, (derivZPoly_rules (R := F) (n := r)).1, Polynomial.coeff_derivative,
        MvPolynomial.coeff_C_mul, coeff_epsCoeff, mul_comm]
      simp only [Nat.cast_add, Nat.cast_one]
    let R := derivZPoly P * Q - P * derivZPoly Q
    have hVan : ∀ u < u₀, epsCoeff u R = 0 := by
      intro u hu
      have h1 : epsCoeff u (derivZPoly P * Q) = 0 := by
        rw [hEpsConv]; refine Finset.sum_eq_zero fun w hw => ?_
        rw [heps_derivZ]
        by_cases hw1 : w + 1 < u₁
        · rw [hPV (w + 1) hw1, mul_zero, zero_mul]
        · have hw2 : u - w < u₂ := by have := Finset.mem_range.mp hw; omega
          rw [hQV (u - w) hw2, mul_zero]
      have h2 : epsCoeff u (P * derivZPoly Q) = 0 := by
        rw [hEpsConv]; refine Finset.sum_eq_zero fun w hw => ?_
        rw [heps_derivZ]
        by_cases hw1 : w < u₁
        · rw [hPV w hw1, zero_mul]
        · have hw2 : u - w + 1 < u₂ := by have := Finset.mem_range.mp hw; omega
          rw [hQV (u - w + 1) hw2, mul_zero, mul_zero]
      ext α
      have hc1 := congrArg (fun q : MvPolynomial (Fin r) F => q.coeff α) h1
      have hc2 := congrArg (fun q : MvPolynomial (Fin r) F => q.coeff α) h2
      simp only [R, coeff_epsCoeff, MvPolynomial.coeff_sub, Polynomial.coeff_sub,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc1 hc2 ⊢
      rw [hc1, hc2, sub_zero]
    have hAt1 : epsCoeff u₀ (derivZPoly P * Q) =
        MvPolynomial.C (u₁ : F) * (epsCoeff u₁ P * epsCoeff u₂ Q) := by
      rw [hEpsConv]
      by_cases hu1_0 : u₁ = 0
      · rw [Finset.sum_eq_zero]
        · simp [hu1_0]
        · intro w hw
          have hw2 : u₀ - w < u₂ := by have := Finset.mem_range.mp hw; omega
          rw [hQV (u₀ - w) hw2, mul_zero]
      · rw [Finset.sum_eq_single (u₁ - 1)]
        · have h1 : u₁ - 1 + 1 = u₁ := by omega
          have h2 : u₀ - (u₁ - 1) = u₂ := by omega
          rw [heps_derivZ, h1, h2]; simp [mul_assoc]
        · intro w hw hne
          rw [heps_derivZ]
          by_cases hw1 : w + 1 < u₁
          · rw [hPV (w + 1) hw1, mul_zero, zero_mul]
          · have hw2 : u₀ - w < u₂ := by have := Finset.mem_range.mp hw; omega
            rw [hQV (u₀ - w) hw2, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hAt2 : epsCoeff u₀ (P * derivZPoly Q) =
        MvPolynomial.C (u₂ : F) * (epsCoeff u₁ P * epsCoeff u₂ Q) := by
      rw [hEpsConv]
      by_cases hu2_0 : u₂ = 0
      · rw [Finset.sum_eq_zero]
        · simp [hu2_0]
        · intro w hw
          have hw1 : w < u₁ := by have := Finset.mem_range.mp hw; omega
          rw [hPV w hw1, zero_mul]
      · rw [Finset.sum_eq_single u₁]
        · have h2 : u₀ - u₁ + 1 = u₂ := by omega
          rw [heps_derivZ, h2]
          ring
        · intro w hw hne
          rw [heps_derivZ]
          by_cases hw1 : w < u₁
          · rw [hPV w hw1, zero_mul]
          · have hw2 : u₀ - w + 1 < u₂ := by have := Finset.mem_range.mp hw; omega
            rw [hQV (u₀ - w + 1) hw2, mul_zero, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hAtR : epsCoeff u₀ R =
        MvPolynomial.C ((u₁ : F) - (u₂ : F)) * (epsCoeff u₁ P * epsCoeff u₂ Q) := by
      have hsub_eps :
          epsCoeff u₀ R = epsCoeff u₀ (derivZPoly P * Q) - epsCoeff u₀ (P * derivZPoly Q) := by
        ext α; simp [R, coeff_epsCoeff]
      rw [hsub_eps, hAt1, hAt2, map_sub, sub_mul]
    have hDiffNe : (u₁ : F) - (u₂ : F) ≠ 0 := by
      intro h0; exact hne_u (Nat.cast_injective (sub_eq_zero.mp h0))
    have hCNe : MvPolynomial.C ((u₁ : F) - (u₂ : F)) ≠ (0 : MvPolynomial (Fin r) F) := by
      intro h0
      have hc := congrArg (fun q : MvPolynomial (Fin r) F => q.coeff 0) h0
      simp only [MvPolynomial.coeff_C, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact hDiffNe hc
    have hAtNe : epsCoeff u₀ R ≠ 0 := by
      rw [hAtR]; exact mul_ne_zero hCNe (mul_ne_zero hPN hQN)
    rcases hCharZOrder hVan hAtNe with ⟨hR_ne, hR_ord⟩
    exact ⟨hR_ne, hR_ord, by rw [hR_ord, hAtR]⟩
  · intro v P Q hP hQ hu_eq hTopNe
    rcases mvZOrder_spec hP with ⟨hPV, _, _⟩
    rcases mvZOrder_spec hQ with ⟨hQV, _, _⟩
    let u₁ := mvZOrder P
    have heps_pderiv : ∀ (A : MvPolynomial (Fin r) (Polynomial F)) (w : ℕ),
        epsCoeff w (MvPolynomial.pderiv v A) = MvPolynomial.pderiv v (epsCoeff w A) := by
      intro A w; ext1 α
      rw [coeff_epsCoeff, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, coeff_epsCoeff,
        ← Nat.cast_add_one, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C]
      simp only [Nat.cast_add, Nat.cast_one]
    let R := MvPolynomial.pderiv v P * Q - P * MvPolynomial.pderiv v Q
    have hVan : ∀ u < 2 * u₁, epsCoeff u R = 0 := by
      intro u hu
      have h1 : epsCoeff u (MvPolynomial.pderiv v P * Q) = 0 := by
        rw [hEpsConv]; refine Finset.sum_eq_zero fun w hw => ?_
        rw [heps_pderiv]
        by_cases hw1 : w < u₁
        · rw [hPV w hw1, map_zero, zero_mul]
        · have hw2 : u - w < mvZOrder Q := by
            have := Finset.mem_range.mp hw; dsimp [u₁] at hu hw1; omega
          rw [hQV (u - w) hw2, mul_zero]
      have h2 : epsCoeff u (P * MvPolynomial.pderiv v Q) = 0 := by
        rw [hEpsConv]; refine Finset.sum_eq_zero fun w hw => ?_
        rw [heps_pderiv]
        by_cases hw1 : w < u₁
        · rw [hPV w hw1, zero_mul]
        · have hw2 : u - w < mvZOrder Q := by
            have := Finset.mem_range.mp hw; dsimp [u₁] at hu hw1; omega
          rw [hQV (u - w) hw2, map_zero, mul_zero]
      ext α
      have hc1 := congrArg (fun q : MvPolynomial (Fin r) F => q.coeff α) h1
      have hc2 := congrArg (fun q : MvPolynomial (Fin r) F => q.coeff α) h2
      simp only [R, coeff_epsCoeff, MvPolynomial.coeff_sub, Polynomial.coeff_sub,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc1 hc2 ⊢
      rw [hc1, hc2, sub_zero]
    have hAt : epsCoeff (2 * u₁) R =
        MvPolynomial.pderiv v (epsCoeff u₁ P) * epsCoeff (mvZOrder Q) Q -
          epsCoeff u₁ P * MvPolynomial.pderiv v (epsCoeff (mvZOrder Q) Q) := by
      have hsub_eps : epsCoeff (2 * u₁) R =
          epsCoeff (2 * u₁) (MvPolynomial.pderiv v P * Q) -
            epsCoeff (2 * u₁) (P * MvPolynomial.pderiv v Q) := by
        ext α; simp [R, coeff_epsCoeff]
      rw [hsub_eps, hEpsConv, hEpsConv, Finset.sum_eq_single u₁, Finset.sum_eq_single u₁]
      · have h2 : 2 * u₁ - u₁ = mvZOrder Q := by dsimp [u₁]; omega
        rw [heps_pderiv, heps_pderiv, h2]
      · intro w hw hne; rw [heps_pderiv]
        by_cases hw1 : w < u₁
        · rw [hPV w hw1, zero_mul]
        · have hw2 : 2 * u₁ - w < mvZOrder Q := by
            have := Finset.mem_range.mp hw; dsimp [u₁] at hw1 hne ⊢; omega
          rw [hQV _ hw2, map_zero, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro w hw hne; rw [heps_pderiv]
        by_cases hw1 : w < u₁
        · rw [hPV w hw1, map_zero, zero_mul]
        · have hw2 : 2 * u₁ - w < mvZOrder Q := by
            have := Finset.mem_range.mp hw; dsimp [u₁] at hw1 hne ⊢; omega
          rw [hQV _ hw2, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hAtNe : epsCoeff (2 * u₁) R ≠ 0 := by rw [hAt]; exact hTopNe
    rcases hCharZOrder hVan hAtNe with ⟨hR_ne, hR_ord⟩
    exact ⟨hR_ne, hR_ord, by rw [hR_ord, hAt]⟩

/-- Multiplicativity and uniqueness of `(yzEpsOrder, yzStripEps)` over a field. -/
theorem yzEpsOrder_mul_and_unique {F : Type*} [Field F] {r : ℕ} :
    (∀ {P P_til : YZPoly F r} {a : ℕ},
      P = MvPolynomial.C (Polynomial.C (Polynomial.X ^ a : Polynomial F)) * P_til →
      evalEps0 P_til ≠ 0 →
      P ≠ 0 ∧ yzEpsOrder P = a ∧ yzStripEps a P = P_til) ∧
    (∀ {A B : YZPoly F r}, A ≠ 0 → B ≠ 0 →
      A * B ≠ 0 ∧
      yzEpsOrder (A * B) = yzEpsOrder A + yzEpsOrder B ∧
      evalEps0 (yzStripEps (yzEpsOrder (A * B)) (A * B)) =
        evalEps0 (yzStripEps (yzEpsOrder A) A) * evalEps0 (yzStripEps (yzEpsOrder B) B)) := by
  have hCancelEpsPow : ∀ (a : ℕ) {Z₁ Z₂ : YZPoly F r},
      MvPolynomial.C (Polynomial.C (Polynomial.X ^ a : Polynomial F)) * Z₁ =
        MvPolynomial.C (Polynomial.C (Polynomial.X ^ a : Polynomial F)) * Z₂ → Z₁ = Z₂ := by
    intro a Z₁ Z₂ hEq
    have hX_ne :
        (MvPolynomial.C (Polynomial.C (Polynomial.X ^ a : Polynomial F)) : YZPoly F r) ≠ 0 := by
      rw [ne_eq, MvPolynomial.C_eq_zero, Polynomial.C_eq_zero]
      exact pow_ne_zero a Polynomial.X_ne_zero
    exact mul_left_cancel₀ hX_ne hEq
  have hUnique : ∀ {P P_til : YZPoly F r} {a : ℕ},
      P = MvPolynomial.C (Polynomial.C (Polynomial.X ^ a : Polynomial F)) * P_til →
      evalEps0 P_til ≠ 0 →
      P ≠ 0 ∧ yzEpsOrder P = a ∧ yzStripEps a P = P_til := by
    intro P P_til a hEq hEvNe
    have hP_ne : P ≠ 0 := by
      intro h0; rw [h0] at hEq
      have hZ : P_til = 0 := hCancelEpsPow a (by rw [mul_zero, ← hEq])
      rw [hZ, map_zero] at hEvNe; exact hEvNe rfl
    rcases yzEpsOrder_spec hP_ne with ⟨_, hP_sp, hEvSp⟩
    let b := yzEpsOrder P
    have hab : b = a := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have ha_sp : a = b + (a - b) := by omega
        have hEq' := hP_sp.symm.trans hEq
        rw [ha_sp, pow_add, Polynomial.C_mul, MvPolynomial.C_mul, mul_assoc] at hEq'
        have hSt := hCancelEpsPow b hEq'
        have hev := congrArg evalEps0 hSt
        have hXpos0 : evalEps0
            (MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ (a - b))) :
              YZPoly F r) = 0 := by
          obtain ⟨k, hk⟩ : ∃ k, a - b = k + 1 := ⟨a - b - 1, by omega⟩
          rw [hk]; simp [evalEps0, pow_succ]
        rw [map_mul, hXpos0, zero_mul] at hev
        exact hEvSp hev
      · have hb_sp : yzEpsOrder P = a + (b - a) := by dsimp [b]; omega
        have hEq' := hEq.symm.trans hP_sp
        rw [hb_sp, pow_add, Polynomial.C_mul, MvPolynomial.C_mul, mul_assoc] at hEq'
        have hSt := hCancelEpsPow a hEq'
        have hev := congrArg evalEps0 hSt
        have hXpos0 : evalEps0
            (MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ (b - a))) :
              YZPoly F r) = 0 := by
          obtain ⟨k, hk⟩ : ∃ k, b - a = k + 1 := ⟨b - a - 1, by omega⟩
          rw [hk]; simp [evalEps0, pow_succ]
        rw [map_mul, hXpos0, zero_mul] at hev
        exact hEvNe hev
    subst hab
    exact ⟨hP_ne, rfl, hCancelEpsPow b (hP_sp.symm.trans hEq)⟩
  refine ⟨hUnique, ?_⟩
  intro A B hA hB
  rcases yzEpsOrder_spec hA with ⟨_, hA_eq, hA_ev⟩
  rcases yzEpsOrder_spec hB with ⟨_, hB_eq, hB_ev⟩
  have hProdEq : A * B =
      MvPolynomial.C (Polynomial.C (Polynomial.X ^ (yzEpsOrder A + yzEpsOrder B) : Polynomial F)) *
        (yzStripEps (yzEpsOrder A) A * yzStripEps (yzEpsOrder B) B) := by
    conv_lhs => rw [hA_eq, hB_eq]
    rw [pow_add, Polynomial.C_mul, MvPolynomial.C_mul]
    ring
  have hProdEv : evalEps0 (yzStripEps (yzEpsOrder A) A * yzStripEps (yzEpsOrder B) B) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hA_ev hB_ev
  rcases hUnique hProdEq hProdEv with ⟨hAB_ne, hAB_ord, hAB_st⟩
  refine ⟨hAB_ne, hAB_ord, ?_⟩
  rw [hAB_ord, hAB_st, map_mul]

/-! ## 2. Generalized Gates, Pivot Step, Inductive Loop, and Main Reduction -/

/-- Generalized rational-factor summand gate `(U / V) * (P / Q)`. -/
structure GenGate (F : Type*) [CommSemiring F] (r : ℕ) : Type _ where
  /-- Numerator `YZGate` factor list `U`. -/
  uList : List (YZGate F r)
  /-- Denominator `YZGate` factor list `V`. -/
  vList : List (YZGate F r)
  /-- Rational logarithmic-derivative AST factor `P / Q`. -/
  ast : DLogRatAST F r

/-- Exact numerator `U_G * (evalExactAST G.ast).1` of `G : GenGate F r` in `YZPoly F r`. -/
noncomputable def GenGate.evalNum {F : Type*} [CommRing F] {r : ℕ}
    (G : GenGate F r) : YZPoly F r :=
  evalYZGateList G.uList * (evalExactAST G.ast).1

/-- Exact denominator `V_G * (evalExactAST G.ast).2` of `G : GenGate F r` in `YZPoly F r`. -/
noncomputable def GenGate.evalDen {F : Type*} [CommRing F] {r : ℕ}
    (G : GenGate F r) : YZPoly F r :=
  evalYZGateList G.vList * (evalExactAST G.ast).2

/-- Step-`j` quantitative and structural invariant `GenGate.StepValid N B s j G`. -/
def GenGate.StepValid {F : Type*} [CommRing F] {r : ℕ}
    (N B s j : ℕ) (G : GenGate F r) : Prop :=
  (∀ U ∈ G.uList, U.ValidYZGate) ∧
  (∀ V ∈ G.vList, V.ValidYZGate) ∧
  G.ast.ValidAST ∧
  (G.uList.map YZGate.fanin).sum ≤ 2 ^ j * s ∧
  (G.vList.map YZGate.fanin).sum ≤ 2 ^ j * s ∧
  G.ast.derivDepth ≤ j ∧
  G.ast.zDegBound ≤ 8 * 7 ^ j * s ∧
  G.ast.expBound N ≤ 2 * 7 ^ j * N ∧
  G.ast.cZBound ≤ 6 * 7 ^ j ∧
  G.ast.sizeBound N ≤ B ^ (20 * (7 ^ j - 1)) ∧
  G.evalDen ≠ 0

/-- Next-step `GenGate` combinator `nextGenGate dir G₁ G₂` computing `D(G₁ / G₂)`. -/
noncomputable def nextGenGate {F : Type*} [CommRing F] {r : ℕ}
    (dir : DerivDir r) (G₁ G₂ : GenGate F r) : GenGate F r :=
  let u' := G₁.uList ++ G₂.vList
  let v' := G₁.vList ++ G₂.uList
  let rDiv : DLogRatAST F r := .div G₁.ast G₂.ast
  let dlogUV : DLogRatAST F r :=
    .add (.dlogProd dir u') (.mul (.epsScale (-1)) (.dlogProd dir v'))
  { uList := u'
    vList := v'
    ast := .add (.mul dlogUV rDiv) (.deriv dir rDiv) }

/-- Leading `(ε, z)` extraction for any nonzero `G : GenGate F r` satisfying `StepValid N B s j G`:
both `epsCoeff (mvZOrder n₀) n₀` and `epsCoeff (mvZOrder d₀) d₀` belong to `HasBorderDiag`. -/
theorem genGate_extract_lead_hasBorderDiag {F : Type*} [Field F] [CharZero F]
    {r N B s m_init j : ℕ} (hj : j ≤ m_init)
    (hN_def : N = 8 * 7 ^ m_init * s + m_init + 2)
    {G : GenGate F r} (hVal : G.StepValid N B s j) (hNumNe : G.evalNum ≠ 0) :
    let N_z := (6 + 4 * N) * 7 ^ m_init
    let n₀ := evalEps0 (yzStripEps (yzEpsOrder G.evalNum) G.evalNum)
    let d₀ := evalEps0 (yzStripEps (yzEpsOrder G.evalDen) G.evalDen)
    n₀ ≠ 0 ∧ d₀ ≠ 0 ∧
    HasBorderDiag F r ((N_z + 1) * B ^ (20 * (7 ^ j - 1))) (2 * 7 ^ j * N)
      (epsCoeff (mvZOrder n₀) n₀) ∧
    HasBorderDiag F r ((N_z + 1) * B ^ (20 * (7 ^ j - 1))) (2 * 7 ^ j * N)
      (epsCoeff (mvZOrder d₀) d₀) := by
  rcases hVal with ⟨hU, hV, hAst, _, _, hDep, hZDeg, hExpB, hCZB, hSzB, hDenNe⟩
  have hN_ge1 : 1 ≤ N := by omega
  have hDepN : G.ast.derivDepth + 1 ≤ N := by omega
  have hGateListUnit : ∀ L : List (YZGate F r), (∀ W ∈ L, W.ValidYZGate) →
      ∃ c₀ : F, c₀ ≠ 0 ∧
        evalYZGateList L ≠ 0 ∧
        yzEpsOrder (evalYZGateList L) = 0 ∧
        evalEps0 (yzStripEps 0 (evalYZGateList L)) = evalEps0 (evalYZGateList L) ∧
        mvZOrder (evalEps0 (evalYZGateList L)) = 0 ∧
        epsCoeff 0 (evalEps0 (evalYZGateList L)) = MvPolynomial.C c₀ := by
    intro L hL
    rcases dlogProd_leaf_compile_spec DerivDir.z L hL hN_ge1 with
      ⟨_, _, _, _, c_L, _, _, _, _, _, _, _, hcL0, _, hEps0U, _, _⟩
    have hEvZ0 : epsCoeff 0 (evalEps0 (evalYZGateList L)) = MvPolynomial.C (c_L.coeff 0) := by
      rw [← (evalEps0_liftYZ_commutes (F := F) (r := r)).2.1 0 (evalYZGateList L), hEps0U]
      ext α; simp [coeff_epsCoeff, MvPolynomial.coeff_C]
      split_ifs <;> simp
    have hC_ne : (MvPolynomial.C (c_L.coeff 0) : MvPolynomial (Fin r) F) ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : MvPolynomial (Fin r) F => q.coeff 0) h0
      simp [hcL0] at hc
    have hEvNe : evalEps0 (evalYZGateList L) ≠ 0 := by
      intro h0; rw [h0] at hEvZ0; apply hC_ne; rw [← hEvZ0]; simp
    have hPow0Eq : evalYZGateList L =
        MvPolynomial.C (Polynomial.C (Polynomial.X ^ 0 : Polynomial F)) * evalYZGateList L := by
      simp only [pow_zero, map_one, one_mul]
    rcases (yzEpsOrder_mul_and_unique (F := F) (r := r)).1 hPow0Eq hEvNe with
      ⟨hU_ne, hU_ord, hU_st⟩
    have hm_ord0 : mvZOrder (evalEps0 (evalYZGateList L)) = 0 := by
      by_contra hpos
      have hvan := (mvZOrder_spec hEvNe).1 0 (Nat.pos_of_ne_zero hpos)
      rw [hEvZ0] at hvan; exact hC_ne hvan
    exact ⟨c_L.coeff 0, hcL0, hU_ne, hU_ord, by rw [hU_st], hm_ord0, hEvZ0⟩
  rcases hGateListUnit G.uList hU with ⟨cU, hcU, hU_ne, hU_ord, hU_st, hU_zord, hU_z0⟩
  rcases hGateListUnit G.vList hV with ⟨cV, hcV, hV_ne, hV_ord, hV_st, hV_zord, hV_z0⟩
  have hPast_ne : (evalExactAST G.ast).1 ≠ 0 := right_ne_zero_of_mul hNumNe
  have hQast_ne : (evalExactAST G.ast).2 ≠ 0 := right_ne_zero_of_mul hDenNe
  rcases dlogRatAST_compile_spec G.ast hAst hDepN with
    ⟨sP, sQ, P_circ, Q_circ, L_e, c_L, A_e, hsP, hsQ, hPM, hQM, hPZ, hQZ, hcL0, hAe0, hL0, hMP,
      hMQ⟩
  rcases evalExactAST_zDeg_le hAst with ⟨hzDegP, hzDegQ⟩
  let N_z := (6 + 4 * N) * 7 ^ m_init
  have h7_mono : 7 ^ j ≤ 7 ^ m_init := Nat.pow_le_pow_right (by decide) hj
  have hNz_bound : G.ast.cZBound + G.ast.expBound N * 2 ≤ N_z := by
    dsimp [N_z]
    calc
      G.ast.cZBound + G.ast.expBound N * 2
        ≤ 6 * 7 ^ j + (2 * 7 ^ j * N) * 2 := by omega
      _ = (6 + 4 * N) * 7 ^ j := by ring
      _ ≤ (6 + 4 * N) * 7 ^ m_init := Nat.mul_le_mul_left _ h7_mono
  have hDegStrip : ∀ {W : YZPoly F r} {D_z : ℕ}, W ≠ 0 →
      (∀ α, (W.coeff α).natDegree ≤ D_z) →
      mvZOrder (evalEps0 (yzStripEps (yzEpsOrder W) W)) ≤ D_z := by
    intro W D_z hW hWD
    rcases yzEpsOrder_spec hW with ⟨_, hW_eq, hW_ev⟩
    refine (mvZOrder_spec hW_ev).2.2 D_z fun α => ?_
    by_contra hgt
    obtain ⟨u, hu_gt, hu_ne⟩ :
        ∃ u > D_z, ((evalEps0 (yzStripEps (yzEpsOrder W) W)).coeff α).coeff u ≠ 0 := by
      have hnd := Nat.lt_of_not_le hgt
      have hne_p : (evalEps0 (yzStripEps (yzEpsOrder W) W)).coeff α ≠ 0 := by
        intro h0; rw [h0] at hnd; simp at hnd
      exact ⟨_, hnd, Polynomial.leadingCoeff_ne_zero.mpr hne_p⟩
    rw [← coeff_epsCoeff, ← (evalEps0_liftYZ_commutes (F := F) (r := r)).2.1 u _,
      coeff_epsCoeff, coeff_epsCoeff] at hu_ne
    have hW_u := congrArg (fun R : YZPoly F r => ((R.coeff α).coeff u).coeff (yzEpsOrder W)) hW_eq
    simp only [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul', le_rfl, ↓reduceIte, Nat.sub_self] at hW_u
    have h0_deg : (W.coeff α).coeff u = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hWD α) hu_gt)
    rw [h0_deg, Polynomial.coeff_zero] at hW_u
    exact hu_ne hW_u.symm
  have huP_lt :
      mvZOrder (evalEps0 (yzStripEps (yzEpsOrder (evalExactAST G.ast).1) (evalExactAST G.ast).1)) <
        N - G.ast.derivDepth := by
    have h1 := hDegStrip hPast_ne hzDegP
    have h2 : G.ast.zDegBound ≤ 8 * 7 ^ m_init * s :=
      le_trans hZDeg (Nat.mul_le_mul_right s (Nat.mul_le_mul_left 8 h7_mono))
    omega
  have huQ_lt :
      mvZOrder (evalEps0 (yzStripEps (yzEpsOrder (evalExactAST G.ast).2) (evalExactAST G.ast).2)) <
        N - G.ast.derivDepth := by
    have h1 := hDegStrip hQast_ne hzDegQ
    have h2 : G.ast.zDegBound ≤ 8 * 7 ^ m_init * s :=
      le_trans hZDeg (Nat.mul_le_mul_right s (Nat.mul_le_mul_left 8 h7_mono))
    omega
  rcases extractZCoeff_border_from_modZPow P_circ hPM hPZ hNz_bound hPast_ne hcL0 hAe0 hL0 hMP
      huP_lt with ⟨_, hbP_raw⟩
  rcases extractZCoeff_border_from_modZPow Q_circ hQM hQZ hNz_bound hQast_ne hcL0 hAe0 hL0 hMQ
      huQ_lt with ⟨_, hbQ_raw⟩
  have hPadBorder : ∀ {s₁ s₂ E₁ E₂ : ℕ} {f : MvPolynomial (Fin r) F},
      s₁ ≤ s₂ → E₁ ≤ E₂ → HasBorderDiag F r s₁ E₁ f → HasBorderDiag F r s₂ E₂ f := by
    intro s₁ s₂ E₁ E₂ f hs hE ⟨M, D, hDM, hAp⟩
    rcases D.padTo_spec (m₂ := s₂) hs (le_trans hDM hE) with ⟨hPE, hPM⟩
    exact ⟨M, D.padTo s₂, hPM, hPE.symm ▸ hAp⟩
  rcases (yzEpsOrder_mul_and_unique (F := F) (r := r)).2 hU_ne hPast_ne with ⟨_, _, hEvNum⟩
  rcases (yzEpsOrder_mul_and_unique (F := F) (r := r)).2 hV_ne hQast_ne with ⟨_, _, hEvDen⟩
  have hn0_eq : evalEps0 (yzStripEps (yzEpsOrder G.evalNum) G.evalNum) =
      evalEps0 (evalYZGateList G.uList) *
        evalEps0 (yzStripEps (yzEpsOrder (evalExactAST G.ast).1) (evalExactAST G.ast).1) := by
    unfold GenGate.evalNum
    rw [hEvNum, hU_ord, hU_st]
  have hd0_eq : evalEps0 (yzStripEps (yzEpsOrder G.evalDen) G.evalDen) =
      evalEps0 (evalYZGateList G.vList) *
        evalEps0 (yzStripEps (yzEpsOrder (evalExactAST G.ast).2) (evalExactAST G.ast).2) := by
    unfold GenGate.evalDen
    rw [hEvDen, hV_ord, hV_st]
  rcases (yzEpsOrder_spec hPast_ne).2 with ⟨_, hp0_ne⟩
  rcases (yzEpsOrder_spec hQast_ne).2 with ⟨_, hq0_ne⟩
  have hU_ev_ne : evalEps0 (evalYZGateList G.uList) ≠ 0 := by
    intro h0; rw [h0] at hU_z0
    have hc := congrArg (fun q : MvPolynomial (Fin r) F => q.coeff 0) hU_z0
    simp only [coeff_epsCoeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      MvPolynomial.coeff_C] at hc
    exact hcU hc.symm
  have hV_ev_ne : evalEps0 (evalYZGateList G.vList) ≠ 0 := by
    intro h0; rw [h0] at hV_z0
    have hc := congrArg (fun q : MvPolynomial (Fin r) F => q.coeff 0) hV_z0
    simp only [coeff_epsCoeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      MvPolynomial.coeff_C] at hc
    exact hcV hc.symm
  rcases (mvZOrder_mul_and_quotient_deriv (F := F) (r := r)).1 hU_ev_ne hp0_ne with
    ⟨hn0_ne, _, hn0_lead⟩
  rcases (mvZOrder_mul_and_quotient_deriv (F := F) (r := r)).1 hV_ev_ne hq0_ne with
    ⟨hd0_ne, _, hd0_lead⟩
  rw [hU_zord, hU_z0] at hn0_lead
  rw [hV_zord, hV_z0] at hd0_lead
  refine ⟨by rw [hn0_eq]; exact hn0_ne, by rw [hd0_eq]; exact hd0_ne, ?_, ?_⟩
  · rw [hn0_eq, hn0_lead]
    exact hPadBorder (Nat.mul_le_mul_left _ (le_trans hsP hSzB)) hExpB
      ((hasBorderDiag_closure_rules (F := F) (n := r)).2.2.1 cU hbP_raw)
  · rw [hd0_eq, hd0_lead]
    exact hPadBorder (Nat.mul_le_mul_left _ (le_trans hsQ hSzB)) hExpB
      ((hasBorderDiag_closure_rules (F := F) (n := r)).2.2.1 cV hbQ_raw)

/-- Exact polynomial factorization and quantitative `StepValid` recurrence for
`nextGenGate dir G₁ G₂`. -/
theorem nextGenGate_step_valid {F : Type*} [Field F] [CharZero F]
    {r N B s d m_init j : ℕ} (hj_lt : j < m_init)
    (hN_def : N = 8 * 7 ^ m_init * s + m_init + 2)
    (hB_def : B = 512 * (s + d + 4) * 49 ^ m_init)
    (dir : DerivDir r) {G₁ G₂ : GenGate F r}
    (hV₁ : G₁.StepValid N B s j) (hV₂ : G₂.StepValid N B s j)
    (hNum₂ : G₂.evalNum ≠ 0) :
    (nextGenGate dir G₁ G₂).StepValid N B s (j + 1) ∧
    ∃ C_com : YZPoly F r,
      C_com ≠ 0 ∧
      (nextGenGate dir G₁ G₂).evalNum =
        C_com * (applyDerivDir dir (G₁.evalNum * G₂.evalDen) * (G₁.evalDen * G₂.evalNum) -
          (G₁.evalNum * G₂.evalDen) * applyDerivDir dir (G₁.evalDen * G₂.evalNum)) ∧
      (nextGenGate dir G₁ G₂).evalDen = C_com * (G₁.evalDen * G₂.evalNum) ^ 2 := by
  rcases hV₁ with ⟨hU₁, hV_l₁, hAst₁, hSumU₁, hSumV₁, hDep₁, hZ₁, hExp₁, hCZ₁, hSz₁, hDen₁⟩
  rcases hV₂ with ⟨hU₂, hV_l₂, hAst₂, hSumU₂, hSumV₂, hDep₂, hZ₂, hExp₂, hCZ₂, hSz₂, hDen₂⟩
  have hListApp : ∀ L₁ L₂ : List (YZGate F r),
      evalYZGateList (L₁ ++ L₂) = evalYZGateList L₁ * evalYZGateList L₂ := by
    intro L₁ L₂; simp [evalYZGateList, List.map_append, List.prod_append]
  have hGateNe : ∀ L : List (YZGate F r), (∀ W ∈ L, W.ValidYZGate) → evalYZGateList L ≠ 0 := by
    intro L hL
    rcases dlogProd_leaf_compile_spec DerivDir.z L hL (by omega : 1 ≤ N) with
      ⟨_, _, _, _, c_L, _, _, _, _, _, _, _, hcL0, _, hEps0, _, _⟩
    intro h0; rw [h0] at hEps0
    have hc := congrArg (fun Q : MvPolynomial (Fin r) (Polynomial F) => (Q.coeff 0).coeff 0) hEps0
    simp only [coeff_epsCoeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      MvPolynomial.coeff_C] at hc
    exact hcL0 hc.symm
  let u' := G₁.uList ++ G₂.vList
  let v' := G₁.vList ++ G₂.uList
  have hu'_val : ∀ W ∈ u', W.ValidYZGate := fun W hW => by
    rcases List.mem_append.mp hW with h1 | h2; exacts [hU₁ W h1, hV_l₂ W h2]
  have hv'_val : ∀ W ∈ v', W.ValidYZGate := fun W hW => by
    rcases List.mem_append.mp hW with h1 | h2; exacts [hV_l₁ W h1, hU₂ W h2]
  have hU'_ne : evalYZGateList u' ≠ 0 := hGateNe u' hu'_val
  have hQ₁_ne : (evalExactAST G₁.ast).2 ≠ 0 := right_ne_zero_of_mul hDen₁
  have hP₂_ne : (evalExactAST G₂.ast).1 ≠ 0 := right_ne_zero_of_mul hNum₂
  let R_num := (evalExactAST G₁.ast).1 * (evalExactAST G₂.ast).2
  let R_den := (evalExactAST G₁.ast).2 * (evalExactAST G₂.ast).1
  have hRden_ne : R_den ≠ 0 := mul_ne_zero hQ₁_ne hP₂_ne
  let C_com : YZPoly F r := evalYZGateList u' * R_den
  have hCcom_ne : C_com ≠ 0 := mul_ne_zero hU'_ne hRden_ne
  rcases applyDerivDir_rules (F := F) (r := r) dir with ⟨_, _, _, hdMul, _, _, _⟩
  have hNumDenEq :
      (nextGenGate dir G₁ G₂).evalNum =
        C_com * (applyDerivDir dir (G₁.evalNum * G₂.evalDen) * (G₁.evalDen * G₂.evalNum) -
          (G₁.evalNum * G₂.evalDen) * applyDerivDir dir (G₁.evalDen * G₂.evalNum)) ∧
      (nextGenGate dir G₁ G₂).evalDen = C_com * (G₁.evalDen * G₂.evalNum) ^ 2 := by
    have hG1_G2_prod1 : G₁.evalNum * G₂.evalDen = evalYZGateList u' * R_num := by
      dsimp [GenGate.evalNum, GenGate.evalDen, u', R_num]
      rw [hListApp]; ring
    have hG1_G2_prod2 : G₁.evalDen * G₂.evalNum = evalYZGateList v' * R_den := by
      dsimp [GenGate.evalNum, GenGate.evalDen, v', R_den]
      rw [hListApp]; ring
    rw [hG1_G2_prod1, hG1_G2_prod2]
    unfold nextGenGate GenGate.evalNum GenGate.evalDen
    dsimp [evalExactAST, u', v', R_num, R_den, C_com]
    simp only [map_neg, map_one, one_mul]
    rw [hdMul (evalYZGateList (G₁.uList ++ G₂.vList))
          ((evalExactAST G₁.ast).1 * (evalExactAST G₂.ast).2),
        hdMul (evalYZGateList (G₁.vList ++ G₂.uList))
          ((evalExactAST G₁.ast).2 * (evalExactAST G₂.ast).1)]
    exact ⟨by ring, by ring⟩
  refine ⟨⟨hu'_val, hv'_val, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    C_com, hCcom_ne, hNumDenEq.1, hNumDenEq.2⟩
  · dsimp [nextGenGate, DLogRatAST.ValidAST]
    exact ⟨⟨⟨hu'_val, trivial, hv'_val⟩, hAst₁, hAst₂⟩, hAst₁, hAst₂⟩
  · simp only [nextGenGate, List.map_append, List.sum_append, pow_succ', two_mul, Nat.add_mul]
    exact Nat.add_le_add hSumU₁ hSumV₂
  · simp only [nextGenGate, List.map_append, List.sum_append, pow_succ', two_mul, Nat.add_mul]
    exact Nat.add_le_add hSumV₁ hSumU₂
  · dsimp [nextGenGate, DLogRatAST.derivDepth]
    omega
  · dsimp [nextGenGate, DLogRatAST.zDegBound]
    simp only [List.map_append, List.sum_append]
    have h2_le_7 : 2 ^ j ≤ 7 ^ j := Nat.pow_le_pow_left (by omega) j
    have hu1_7 : (G₁.uList.map YZGate.fanin).sum ≤ 7 ^ j * s :=
      le_trans hSumU₁ (Nat.mul_le_mul_right s h2_le_7)
    have hv1_7 : (G₁.vList.map YZGate.fanin).sum ≤ 7 ^ j * s :=
      le_trans hSumV₁ (Nat.mul_le_mul_right s h2_le_7)
    have hu2_7 : (G₂.uList.map YZGate.fanin).sum ≤ 7 ^ j * s :=
      le_trans hSumU₂ (Nat.mul_le_mul_right s h2_le_7)
    have hv2_7 : (G₂.vList.map YZGate.fanin).sum ≤ 7 ^ j * s :=
      le_trans hSumV₂ (Nat.mul_le_mul_right s h2_le_7)
    rw [Nat.mul_assoc 8 (7 ^ j) s] at hZ₁ hZ₂
    rw [pow_succ' 7 j, show 8 * (7 * 7 ^ j) * s = 56 * (7 ^ j * s) by ring]
    omega
  · dsimp [nextGenGate, DLogRatAST.expBound]
    have h7_pos : 1 ≤ 7 ^ j := Nat.one_le_pow j 7 (by omega)
    have hN_le_7jN : N ≤ 7 ^ j * N := by
      calc N = 1 * N := (Nat.one_mul N).symm
      _ ≤ 7 ^ j * N := Nat.mul_le_mul_right N h7_pos
    rw [Nat.mul_assoc 2 (7 ^ j) N] at hExp₁ hExp₂
    rw [pow_succ' 7 j, show 2 * (7 * 7 ^ j) * N = 14 * (7 ^ j * N) by ring]
    omega
  · dsimp [nextGenGate, DLogRatAST.cZBound]
    have hpow7 : 7 ^ (j + 1) = 7 * 7 ^ j := pow_succ' 7 j
    have h7_pos : 1 ≤ 7 ^ j := Nat.one_le_pow j 7 (by omega)
    rw [hpow7]
    omega
  · have h49_pos : 1 ≤ 49 ^ m_init := Nat.one_le_pow m_init 49 (by omega)
    have h7m_pos : 1 ≤ 7 ^ m_init := Nat.one_le_pow m_init 7 (by omega)
    have hB_ge : 2048 ≤ B := by
      rw [hB_def]
      calc
        2048 = 2048 * 1 := (Nat.mul_one 2048).symm
        _ ≤ (512 * (s + d + 4)) * 49 ^ m_init := Nat.mul_le_mul (by omega) h49_pos
    have hm_le_7 : m_init ≤ 7 ^ m_init := by
      clear *-
      induction m_init with
      | zero => omega
      | succ m ih => rw [pow_succ]; have := Nat.one_le_pow m 7 (by omega); omega
    have h7_49 : 7 ^ m_init ≤ 49 ^ m_init := Nat.pow_le_pow_left (by omega) m_init
    have hN_7 : N ≤ (8 * s + 3) * 7 ^ m_init := by
      rw [hN_def]
      calc
        8 * 7 ^ m_init * s + m_init + 2
          = (8 * s) * 7 ^ m_init + m_init + 2 * 1 := by ring
        _ ≤ (8 * s) * 7 ^ m_init + 7 ^ m_init + 2 * 7 ^ m_init :=
            Nat.add_le_add (Nat.add_le_add_left hm_le_7 _) (Nat.mul_le_mul_left 2 h7m_pos)
        _ = (8 * s + 3) * 7 ^ m_init := by ring
    have hN_le_B : N ≤ B := by
      rw [hB_def]
      exact le_trans hN_7 (Nat.mul_le_mul (by omega) h7_49)
    have h2j_s_le_B : 2 ^ (j + 1) * s ≤ B := by
      rw [hB_def]
      have h2_49 : 2 ^ (j + 1) ≤ 49 ^ m_init :=
        le_trans (Nat.pow_le_pow_right (by omega) (by omega : j + 1 ≤ m_init))
          (Nat.pow_le_pow_left (by omega) m_init)
      calc
        2 ^ (j + 1) * s = s * 2 ^ (j + 1) := mul_comm _ _
        _ ≤ (512 * (s + d + 4)) * 49 ^ m_init := Nat.mul_le_mul (by omega) h2_49
    have hEj_le_B : 2 * 7 ^ j * N ≤ B := by
      rw [hB_def]
      have h1 : 7 ^ j * 7 ^ m_init ≤ 49 ^ m_init := by
        calc
          7 ^ j * 7 ^ m_init ≤ 7 ^ m_init * 7 ^ m_init :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega : j ≤ m_init))
          _ = 49 ^ m_init := by rw [← Nat.mul_pow]
      calc
        2 * 7 ^ j * N ≤ 2 * 7 ^ j * ((8 * s + 3) * 7 ^ m_init) := Nat.mul_le_mul_left _ hN_7
        _ = (16 * s + 6) * (7 ^ j * 7 ^ m_init) := by ring
        _ ≤ (16 * s + 6) * 49 ^ m_init := Nat.mul_le_mul_left _ h1
        _ ≤ (512 * (s + d + 4)) * 49 ^ m_init := Nat.mul_le_mul_right _ (by omega)
    let Sj := B ^ (20 * (7 ^ j - 1))
    let rDiv : DLogRatAST F r := .div G₁.ast G₂.ast
    let dU : DLogRatAST F r := .dlogProd dir u'
    let dV : DLogRatAST F r := .dlogProd dir v'
    let dlogUV : DLogRatAST F r := .add dU (.mul (.epsScale (-1)) dV)
    have hErDiv : rDiv.expBound N ≤ 2 * B := by
      dsimp [rDiv, DLogRatAST.expBound]; linarith [hExp₁, hExp₂, hEj_le_B]
    have hSrDiv : rDiv.sizeBound N ≤ 3 * B * Sj ^ 2 := by
      dsimp [rDiv, DLogRatAST.sizeBound]
      have h1 : G₁.ast.sizeBound N * G₂.ast.sizeBound N ≤ Sj ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hSz₁ hSz₂
      have h2 : G₁.ast.expBound N + G₂.ast.expBound N + 1 ≤ 3 * B := by
        linarith [hExp₁, hExp₂, hEj_le_B, hB_ge]
      calc
        G₁.ast.sizeBound N * G₂.ast.sizeBound N * (G₁.ast.expBound N + G₂.ast.expBound N + 1)
          ≤ Sj ^ 2 * (3 * B) := Nat.mul_le_mul h1 h2
        _ = 3 * B * Sj ^ 2 := by ring
    have hSdU : dU.sizeBound N ≤ 3 * B ^ 3 := by
      dsimp [dU, DLogRatAST.sizeBound]
      have hsum_u : (u'.map YZGate.fanin).sum ≤ B := by
        have h1 : (u'.map YZGate.fanin).sum ≤ 2 ^ (j + 1) * s := by
          simp only [u', List.map_append, List.sum_append, pow_succ', two_mul, Nat.add_mul]
          exact Nat.add_le_add hSumU₁ hSumV₂
        exact le_trans h1 h2j_s_le_B
      have hNp1 : N + 1 ≤ 2 * B := by linarith
      calc
        (u'.map YZGate.fanin).sum * N * (N + 1) + 1
          ≤ B * B * (2 * B) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul hsum_u hN_le_B) hNp1) 1
        _ = 2 * B ^ 3 + 1 := by ring
        _ ≤ 2 * B ^ 3 + B ^ 3 := Nat.add_le_add_left (Nat.one_le_pow 3 B (by omega)) _
        _ = 3 * B ^ 3 := by ring
    have hSdV : dV.sizeBound N ≤ 3 * B ^ 3 := by
      dsimp [dV, DLogRatAST.sizeBound]
      have hsum_v : (v'.map YZGate.fanin).sum ≤ B := by
        have h1 : (v'.map YZGate.fanin).sum ≤ 2 ^ (j + 1) * s := by
          simp only [v', List.map_append, List.sum_append, pow_succ', two_mul, Nat.add_mul]
          exact Nat.add_le_add hSumV₁ hSumU₂
        exact le_trans h1 h2j_s_le_B
      have hNp1 : N + 1 ≤ 2 * B := by linarith
      calc
        (v'.map YZGate.fanin).sum * N * (N + 1) + 1
          ≤ B * B * (2 * B) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul hsum_v hN_le_B) hNp1) 1
        _ = 2 * B ^ 3 + 1 := by ring
        _ ≤ 2 * B ^ 3 + B ^ 3 := Nat.add_le_add_left (Nat.one_le_pow 3 B (by omega)) _
        _ = 3 * B ^ 3 := by ring
    have hSdlogUV : dlogUV.sizeBound N ≤ B ^ 9 := by
      dsimp [dlogUV, DLogRatAST.sizeBound, DLogRatAST.expBound, dU, dV]
      change 2 * dU.sizeBound N * (1 * dV.sizeBound N * (0 + N + 1)) * (N + (0 + N) + 1) ≤ B ^ 9
      have h1 : 0 + N + 1 ≤ 2 * B := by linarith
      have h2 : N + (0 + N) + 1 ≤ 3 * B := by linarith
      have hmul1 : 1 * dV.sizeBound N * (0 + N + 1) ≤ 6 * B ^ 4 := by
        calc
          1 * dV.sizeBound N * (0 + N + 1) ≤ (3 * B ^ 3) * (2 * B) := by
            rw [one_mul]; exact Nat.mul_le_mul hSdV h1
          _ = 6 * B ^ 4 := by ring
      calc
        2 * dU.sizeBound N * (1 * dV.sizeBound N * (0 + N + 1)) * (N + (0 + N) + 1)
          ≤ (2 * (3 * B ^ 3)) * (6 * B ^ 4) * (3 * B) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hSdU) hmul1) h2
        _ = 108 * B ^ 8 := by ring
        _ ≤ B * B ^ 8 := Nat.mul_le_mul_right _ (by omega)
        _ = B ^ 9 := by ring
    have hSmul : (DLogRatAST.mul dlogUV rDiv).sizeBound N ≤ B ^ 12 * Sj ^ 2 := by
      dsimp [DLogRatAST.sizeBound]
      have hEdlog : dlogUV.expBound N = 2 * N := by
        dsimp [dlogUV, dU, dV, DLogRatAST.expBound]; omega
      have hEsum : dlogUV.expBound N + rDiv.expBound N + 1 ≤ 5 * B := by linarith
      calc
        dlogUV.sizeBound N * rDiv.sizeBound N * (dlogUV.expBound N + rDiv.expBound N + 1)
          ≤ B ^ 9 * (3 * B * Sj ^ 2) * (5 * B) :=
            Nat.mul_le_mul (Nat.mul_le_mul hSdlogUV hSrDiv) hEsum
        _ = 15 * B ^ 11 * Sj ^ 2 := by ring
        _ ≤ B * B ^ 11 * Sj ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = B ^ 12 * Sj ^ 2 := by ring
    have hSder : (DLogRatAST.deriv dir rDiv).sizeBound N ≤ B ^ 5 * Sj ^ 4 := by
      dsimp [DLogRatAST.sizeBound]
      have h1 : (rDiv.sizeBound N) ^ 2 ≤ 9 * B ^ 2 * Sj ^ 4 := by
        calc
          (rDiv.sizeBound N) ^ 2 ≤ (3 * B * Sj ^ 2) ^ 2 := Nat.pow_le_pow_left hSrDiv 2
          _ = 9 * B ^ 2 * Sj ^ 4 := by ring
      have h2 : rDiv.expBound N + 2 ≤ 3 * B := by linarith
      have h3 : 2 * rDiv.expBound N + 1 ≤ 5 * B := by linarith
      calc
        2 * (rDiv.sizeBound N) ^ 2 * (rDiv.expBound N + 2) * (2 * rDiv.expBound N + 1)
          ≤ (2 * (9 * B ^ 2 * Sj ^ 4)) * (3 * B) * (5 * B) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2) h3
        _ = 270 * B ^ 4 * Sj ^ 4 := by ring
        _ ≤ B * B ^ 4 * Sj ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = B ^ 5 * Sj ^ 4 := by ring
    change (DLogRatAST.add (DLogRatAST.mul dlogUV rDiv)
      (DLogRatAST.deriv dir rDiv)).sizeBound N ≤ _
    dsimp [DLogRatAST.sizeBound]
    have hEtot : (DLogRatAST.mul dlogUV rDiv).expBound N +
        (DLogRatAST.deriv dir rDiv).expBound N + 1 ≤ 9 * B := by
      dsimp [DLogRatAST.expBound, dlogUV, dU, dV]
      linarith [hErDiv, hN_le_B, hB_ge]
    have hStepProd : 2 * (DLogRatAST.mul dlogUV rDiv).sizeBound N *
        (DLogRatAST.deriv dir rDiv).sizeBound N *
        ((DLogRatAST.mul dlogUV rDiv).expBound N +
          (DLogRatAST.deriv dir rDiv).expBound N + 1) ≤
        B ^ 20 * Sj ^ 6 := by
      calc
        2 * (DLogRatAST.mul dlogUV rDiv).sizeBound N *
            (DLogRatAST.deriv dir rDiv).sizeBound N *
            ((DLogRatAST.mul dlogUV rDiv).expBound N +
              (DLogRatAST.deriv dir rDiv).expBound N + 1)
          ≤ (2 * (B ^ 12 * Sj ^ 2)) * (B ^ 5 * Sj ^ 4) * (9 * B) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hSmul) hSder) hEtot
        _ = 18 * B ^ 18 * Sj ^ 6 := by ring
        _ ≤ B ^ 2 * B ^ 18 * Sj ^ 6 := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
            calc
              18 ≤ 2048 * 1 := by omega
              _ ≤ B * B := Nat.mul_le_mul hB_ge (by omega)
              _ = B ^ 2 := (sq B).symm
        _ = B ^ 20 * Sj ^ 6 := by ring
    refine le_trans hStepProd ?_
    dsimp [Sj]
    rw [← pow_mul, ← pow_add]
    refine Nat.pow_le_pow_right (by omega) ?_
    have h7_pos : 1 ≤ 7 ^ j := Nat.one_le_pow j 7 (by omega)
    have hpow7 : 7 ^ (j + 1) = 7 * 7 ^ j := pow_succ' 7 j
    rw [hpow7]
    omega
  · rw [hNumDenEq.2]
    exact mul_ne_zero hCcom_ne (pow_ne_zero 2 (mul_ne_zero hDen₁ hNum₂))

/-- Single divide-and-derive pivot elimination step for `m₂ + 2 ≥ 2` active gates:
either yields an immediate constant-ratio identity `(∏ w ∈ S_final, X w) * Q_lim = P_lim`,
or produces a strictly smaller tuple `Gs_next : Fin (m₂ + 1) → GenGate F r` at step `j + 1`
preserving the inductive invariant. -/
theorem didil_step_pivot_and_deriv {F : Type*} [Field F] [CharZero F]
    {r N B k d s m_init m₂ j : ℕ} {LHSBound : ℕ → ℕ}
    (hjm : j + (m₂ + 2) ≤ m_init) (hm_le_k : m_init ≤ k)
    (hN_def : N = 8 * 7 ^ m_init * s + m_init + 2)
    (hB_def : B = 512 * (s + d + 4) * 49 ^ m_init)
    (hEj_le_B : 2 * 7 ^ j * N ≤ B)
    (hExtSz_le_LHS : ((6 + 4 * N) * 7 ^ m_init + 1) * B ^ (20 * (7 ^ j - 1)) ≤ LHSBound j)
    (hFinSz :
      LHSBound j * LHSBound j * (4 * 7 ^ j * B + B + 1) * (4 * 7 ^ j * B + B + 1) ≤ LHSBound k)
    (hDirSz :
      let s_div := LHSBound j * LHSBound j * (4 * 7 ^ j * B + B + 1)
      let E_div := 4 * 7 ^ j * B + B
      (s_div * s_div * (E_div + E_div + 1) ≤ LHSBound (j + 1)) ∧
      (E_div + E_div ≤ 4 * 7 ^ (j + 1) * B) ∧
      (2 * (s_div * (E_div + 2)) * s_div * (E_div + E_div + 2) ≤ LHSBound (j + 1)) ∧
      (E_div + E_div + 1 ≤ 4 * 7 ^ (j + 1) * B))
    (S_cur : Finset (Fin r)) (hCard : d ≤ S_cur.card + j)
    {A_cur B_cur : MvPolynomial (Fin r) F} (hA_ne : A_cur ≠ 0) (hB_ne : B_cur ≠ 0)
    (hbA : HasBorderDiag F r (LHSBound j) (4 * 7 ^ j * B) A_cur)
    (hbB : HasBorderDiag F r (LHSBound j) (4 * 7 ^ j * B) B_cur)
    {P_LHS Q_LHS : MvPolynomial (Fin r) (Polynomial F)} (hPL_ne : P_LHS ≠ 0) (hQL_ne : Q_LHS ≠ 0)
    (hPL_lead : epsCoeff (mvZOrder P_LHS) P_LHS = (∏ w ∈ S_cur, MvPolynomial.X w) * A_cur)
    (hQL_lead : epsCoeff (mvZOrder Q_LHS) Q_LHS = B_cur)
    (M_cur : ℕ) (Err_num Err_den : YZPoly F r) (hErrDen : evalEps0 Err_den ≠ 0)
    (Gs : Fin (m₂ + 2) → GenGate F r)
    (hGs_val : ∀ i : Fin (m₂ + 2), (Gs i).StepValid N B s j)
    (hHasZero : ∀ i : Fin (m₂ + 2), (Gs i).evalNum ≠ 0)
    (hLfac_spec :
      let L_fac :=
        MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ M_cur)) *
          liftYZ P_LHS * Err_den +
        MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ (M_cur + 1))) * Err_num
      L_fac ≠ 0 ∧ yzEpsOrder L_fac = M_cur ∧
      evalEps0 (yzStripEps M_cur L_fac) = P_LHS * evalEps0 Err_den)
    (hEqCur :
      (MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ M_cur)) *
          liftYZ P_LHS * Err_den +
        MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ (M_cur + 1))) * Err_num) *
        (∏ i : Fin (m₂ + 2), (Gs i).evalDen) =
      liftYZ Q_LHS * Err_den * crossSum (fun i => (Gs i).evalNum) (fun i => (Gs i).evalDen)) :
    (∃ (S_final : Finset (Fin r)) (sP sQ EP EQ : ℕ) (P_lim Q_lim : MvPolynomial (Fin r) F),
      d + 1 - k ≤ S_final.card ∧
      Q_lim ≠ 0 ∧
      HasBorderDiag F r sP EP P_lim ∧
      HasBorderDiag F r sQ EQ Q_lim ∧
      sP * (EP + 1) ≤ LHSBound k ∧
      sQ * (EQ + 1) ≤ LHSBound k ∧
      (∏ w ∈ S_final, MvPolynomial.X w) * Q_lim = P_lim) ∨
    (∃ (S_next : Finset (Fin r)) (A_next B_next : MvPolynomial (Fin r) F)
        (P'_LHS Q'_LHS : MvPolynomial (Fin r) (Polynomial F))
        (M_next : ℕ) (Err_next Err'_den : YZPoly F r)
        (Gs_next : Fin (m₂ + 1) → GenGate F r),
      d ≤ S_next.card + (j + 1) ∧
      A_next ≠ 0 ∧ B_next ≠ 0 ∧
      HasBorderDiag F r (LHSBound (j + 1)) (4 * 7 ^ (j + 1) * B) A_next ∧
      HasBorderDiag F r (LHSBound (j + 1)) (4 * 7 ^ (j + 1) * B) B_next ∧
      P'_LHS ≠ 0 ∧ Q'_LHS ≠ 0 ∧
      epsCoeff (mvZOrder P'_LHS) P'_LHS = (∏ w ∈ S_next, MvPolynomial.X w) * A_next ∧
      epsCoeff (mvZOrder Q'_LHS) Q'_LHS = B_next ∧
      evalEps0 Err'_den ≠ 0 ∧
      (∀ u : Fin (m₂ + 1), (Gs_next u).StepValid N B s (j + 1)) ∧
      ((MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ M_next)) *
          liftYZ P'_LHS * Err'_den +
        MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ (M_next + 1))) * Err_next) *
        (∏ u : Fin (m₂ + 1), (Gs_next u).evalDen) =
        liftYZ Q'_LHS * Err'_den *
          crossSum (fun u => (Gs_next u).evalNum) (fun u => (Gs_next u).evalDen))) := by
  classical
  have hj_le_m : j ≤ m_init := by omega
  have hj_lt_m : j < m_init := by omega
  have hPadBD : ∀ {s₁ s₂ E₁ E₂ : ℕ} {f : MvPolynomial (Fin r) F},
      s₁ ≤ s₂ → E₁ ≤ E₂ → HasBorderDiag F r s₁ E₁ f → HasBorderDiag F r s₂ E₂ f := by
    intro s₁ s₂ E₁ E₂ f hs hE ⟨M, D, hDM, hAp⟩
    rcases D.padTo_spec (m₂ := s₂) hs (le_trans hDM hE) with ⟨hPE, hPM⟩
    exact ⟨M, D.padTo s₂, hPM, hPE.symm ▸ hAp⟩
  let nuEps : Fin (m₂ + 2) → ℤ := fun i =>
    (yzEpsOrder (Gs i).evalNum : ℤ) - (yzEpsOrder (Gs i).evalDen : ℤ)
  obtain ⟨piv, _, hpiv_min⟩ := Finset.exists_min_image Finset.univ nuEps Finset.univ_nonempty
  have hPivLe : yzEpsOrder (Gs piv).evalNum ≤ M_cur + yzEpsOrder (Gs piv).evalDen := by
    by_contra hgt
    have hDenProd_ne : (∏ i : Fin (m₂ + 2), (Gs i).evalDen) ≠ 0 ∧
        yzEpsOrder (∏ i : Fin (m₂ + 2), (Gs i).evalDen) =
          ∑ i : Fin (m₂ + 2), yzEpsOrder (Gs i).evalDen := by
      have hFinProd : ∀ (T : Finset (Fin (m₂ + 2))),
          (∏ i ∈ T, (Gs i).evalDen) ≠ 0 ∧
          yzEpsOrder (∏ i ∈ T, (Gs i).evalDen) = ∑ i ∈ T, yzEpsOrder (Gs i).evalDen := by
        intro T; induction T using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty, Finset.sum_empty]
          have hPow01 : (1 : YZPoly F r) =
              MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ 0)) * 1 := by
            simp only [pow_zero, map_one, one_mul]
          rcases (yzEpsOrder_mul_and_unique (F := F) (r := r)).1 hPow01
            (by simp [evalEps0]) with ⟨h1, h2, _⟩
          exact ⟨h1, h2⟩
        | @insert i T hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi]
          rcases (yzEpsOrder_mul_and_unique (F := F) (r := r)).2
            (hGs_val i).2.2.2.2.2.2.2.2.2.2 ih.1 with ⟨h1, h2, _⟩
          exact ⟨h1, by rw [h2, ih.2]⟩
      exact hFinProd Finset.univ
    rcases (yzEpsOrder_mul_and_unique (F := F) (r := r)).2 hLfac_spec.1 hDenProd_ne.1 with
      ⟨hLHS_ne, hLHS_ord, _⟩
    rw [hLfac_spec.2.1, hDenProd_ne.2] at hLHS_ord
    let c_star := M_cur + ∑ i : Fin (m₂ + 2), yzEpsOrder (Gs i).evalDen
    have hRHS_van : ∀ (α : Fin r →₀ ℕ) (u : ℕ),
        ((((liftYZ Q_LHS * Err_den *
          crossSum (fun i => (Gs i).evalNum) (fun i => (Gs i).evalDen)).coeff α).coeff u).coeff
          c_star) = 0 := by
      have hSummandGt : ∀ i : Fin (m₂ + 2),
          ∀ α u, ∀ c ≤ c_star,
            ((((Gs i).evalNum *
              ∏ w ∈ (Finset.univ : Finset (Fin (m₂ + 2))).erase i,
                (Gs w).evalDen).coeff α).coeff u).coeff c = 0 := by
        intro i α u c hc
        have hErProd : (∏ w ∈ (Finset.univ : Finset (Fin (m₂ + 2))).erase i, (Gs w).evalDen) ≠ 0 ∧
            yzEpsOrder (∏ w ∈ (Finset.univ : Finset (Fin (m₂ + 2))).erase i, (Gs w).evalDen) =
              ∑ w ∈ (Finset.univ : Finset (Fin (m₂ + 2))).erase i, yzEpsOrder (Gs w).evalDen := by
          have hFin : ∀ (T : Finset (Fin (m₂ + 2))),
              (∏ w ∈ T, (Gs w).evalDen) ≠ 0 ∧
              yzEpsOrder (∏ w ∈ T, (Gs w).evalDen) = ∑ w ∈ T, yzEpsOrder (Gs w).evalDen := by
            intro T; induction T using Finset.induction_on with
            | empty =>
              simp only [Finset.prod_empty, Finset.sum_empty]
              have hPow01 : (1 : YZPoly F r) =
                  MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ 0)) * 1 := by
                simp only [pow_zero, map_one, one_mul]
              rcases (yzEpsOrder_mul_and_unique (F := F) (r := r)).1 hPow01
                (by simp [evalEps0]) with ⟨h1, h2, _⟩
              exact ⟨h1, h2⟩
            | @insert w T hw ih =>
              rw [Finset.prod_insert hw, Finset.sum_insert hw]
              rcases (yzEpsOrder_mul_and_unique (F := F) (r := r)).2
                (hGs_val w).2.2.2.2.2.2.2.2.2.2 ih.1 with ⟨h1, h2, _⟩
              exact ⟨h1, by rw [h2, ih.2]⟩
          exact hFin _
        rcases (yzEpsOrder_mul_and_unique (F := F) (r := r)).2 (hHasZero i) hErProd.1 with
          ⟨hT_ne, hT_ord, _⟩
        have hSumSplit := Finset.add_sum_erase Finset.univ
          (fun w : Fin (m₂ + 2) => yzEpsOrder (Gs w).evalDen) (Finset.mem_univ i)
        have hpiv_i := hpiv_min i (Finset.mem_univ i)
        dsimp [nuEps] at hpiv_i
        have hOrdGt : c_star < yzEpsOrder ((Gs i).evalNum *
            ∏ w ∈ (Finset.univ : Finset (Fin (m₂ + 2))).erase i, (Gs w).evalDen) := by
          rw [hT_ord, hErProd.2]; dsimp [c_star]; omega
        exact (yzEpsOrder_spec hT_ne).1 α u c (lt_of_le_of_lt hc hOrdGt)
      intro α u
      rw [MvPolynomial.coeff_mul, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hm_le : c_star - m ≤ c_star := Nat.sub_le _ _
      unfold crossSum
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
        Finset.mul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hSummandGt i p.2 q.2 (c_star - m) hm_le, mul_zero]
    rcases yzEpsOrder_spec hLHS_ne with ⟨_, hLHS_eq_sp, hLHS_ev_ne⟩
    rw [hLHS_ord] at hLHS_eq_sp hLHS_ev_ne
    apply hLHS_ev_ne
    ext α u
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, evalEps0,
      MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
      Polynomial.constantCoeff_apply]
    have hc := congrArg (fun R : YZPoly F r => ((R.coeff α).coeff u).coeff c_star)
      (hLHS_eq_sp.symm.trans hEqCur)
    have hrhs_zero := hRHS_van α u
    dsimp only [c_star] at hc hrhs_zero
    rw [MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at hc
    rw [hc, hrhs_zero]
  let σ := Equiv.swap (0 : Fin (m₂ + 2)) piv
  let G_piv := Gs piv
  have hPivNumNe : G_piv.evalNum ≠ 0 := hHasZero piv
  have hPivDenNe : G_piv.evalDen ≠ 0 := (hGs_val piv).2.2.2.2.2.2.2.2.2.2
  rcases genGate_extract_lead_hasBorderDiag hj_le_m hN_def (hGs_val piv) hPivNumNe with
    ⟨hn_piv_ne, hd_piv_ne, hbn_piv_raw, hbd_piv_raw⟩
  let n_piv := evalEps0 (yzStripEps (yzEpsOrder G_piv.evalNum) G_piv.evalNum)
  let d_piv := evalEps0 (yzStripEps (yzEpsOrder G_piv.evalDen) G_piv.evalDen)
  have hbn_piv : HasBorderDiag F r (LHSBound j) B (epsCoeff (mvZOrder n_piv) n_piv) :=
    hPadBD hExtSz_le_LHS hEj_le_B hbn_piv_raw
  have hbd_piv : HasBorderDiag F r (LHSBound j) B (epsCoeff (mvZOrder d_piv) d_piv) :=
    hPadBD hExtSz_le_LHS hEj_le_B hbd_piv_raw
  let P_div := P_LHS * d_piv
  let Q_div := Q_LHS * n_piv
  rcases (mvZOrder_mul_and_quotient_deriv (F := F) (r := r)).1 hPL_ne hd_piv_ne with
    ⟨hPdiv_ne, _, hPdiv_lead⟩
  rcases (mvZOrder_mul_and_quotient_deriv (F := F) (r := r)).1 hQL_ne hn_piv_ne with
    ⟨hQdiv_ne, _, hQdiv_lead⟩
  rw [hPL_lead, mul_assoc] at hPdiv_lead
  rw [hQL_lead] at hQdiv_lead
  let A_div := A_cur * epsCoeff (mvZOrder d_piv) d_piv
  let B_div := B_cur * epsCoeff (mvZOrder n_piv) n_piv
  have hAdiv_ne : A_div ≠ 0 := mul_ne_zero hA_ne (mvZOrder_spec hd_piv_ne).2.1
  have hBdiv_ne : B_div ≠ 0 := mul_ne_zero hB_ne (mvZOrder_spec hn_piv_ne).2.1
  rcases hasBorderDiag_closure_rules (F := F) (n := r) with ⟨_, _, hbSc, _, hbMul, _⟩
  have hbA_div := hbMul hbA hbd_piv
  have hbB_div := hbMul hbB hbn_piv
  have hDirChoice :
      (∃ c : F, c ≠ 0 ∧ (∏ w ∈ S_cur, MvPolynomial.X w) * A_div = MvPolynomial.C c * B_div) ∨
      (∃ (dir : DerivDir r) (S_next : Finset (Fin r)) (A_next B_next : MvPolynomial (Fin r) F),
        d ≤ S_next.card + (j + 1) ∧
        A_next ≠ 0 ∧ B_next ≠ 0 ∧
        HasBorderDiag F r (LHSBound (j + 1)) (4 * 7 ^ (j + 1) * B) A_next ∧
        HasBorderDiag F r (LHSBound (j + 1)) (4 * 7 ^ (j + 1) * B) B_next ∧
        let P'_LHS := applyDerivDirEps0 dir P_div * Q_div - P_div * applyDerivDirEps0 dir Q_div
        let Q'_LHS := Q_div ^ 2
        P'_LHS ≠ 0 ∧ Q'_LHS ≠ 0 ∧
        epsCoeff (mvZOrder P'_LHS) P'_LHS = (∏ w ∈ S_next, MvPolynomial.X w) * A_next ∧
        epsCoeff (mvZOrder Q'_LHS) Q'_LHS = B_next) := by
    rcases hDirSz with ⟨hSzZ, hEZ, hSzY, hEY⟩
    rcases (mvZOrder_mul_and_quotient_deriv (F := F) (r := r)).1 hQdiv_ne hQdiv_ne with
      ⟨hQ2_ne, _, hQ2_lead⟩
    rw [← sq] at hQ2_ne hQ2_lead
    have hQ2_top : epsCoeff (mvZOrder (Q_div ^ 2)) (Q_div ^ 2) = B_div * B_div := by
      rw [hQ2_lead, hQdiv_lead]
    have hbB_next : HasBorderDiag F r (LHSBound (j + 1)) (4 * 7 ^ (j + 1) * B) (B_div * B_div) :=
      hPadBD hSzZ hEZ (hbMul hbB_div hbB_div)
    by_cases hu_ne : mvZOrder P_div ≠ mvZOrder Q_div
    · right
      rcases (mvZOrder_mul_and_quotient_deriv (F := F) (r := r)).2.1 hPdiv_ne hQdiv_ne hu_ne with
        ⟨hPz_ne, _, hPz_lead⟩
      rw [hPdiv_lead, hQdiv_lead] at hPz_lead
      let c_diff : F := (mvZOrder P_div : F) - (mvZOrder Q_div : F)
      have hc_diff_ne : c_diff ≠ 0 := fun h0 => hu_ne (Nat.cast_injective (sub_eq_zero.mp h0))
      let A_next := MvPolynomial.C c_diff * (A_div * B_div)
      have hAnext_ne : A_next ≠ 0 := by
        have hCne : (MvPolynomial.C c_diff : MvPolynomial (Fin r) F) ≠ 0 := by
          intro h0
          have hc := congrArg (fun q : MvPolynomial (Fin r) F => q.coeff 0) h0
          simp only [MvPolynomial.coeff_C, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          exact hc_diff_ne hc
        exact mul_ne_zero hCne (mul_ne_zero hAdiv_ne hBdiv_ne)
      have hbA_next : HasBorderDiag F r (LHSBound (j + 1)) (4 * 7 ^ (j + 1) * B) A_next :=
        hPadBD hSzZ hEZ (hbSc c_diff (hbMul hbA_div hbB_div))
      refine ⟨DerivDir.z, S_cur, A_next, B_div * B_div, by omega, hAnext_ne,
        mul_ne_zero hBdiv_ne hBdiv_ne, hbA_next, hbB_next, hPz_ne, hQ2_ne, ?_, hQ2_top⟩
      dsimp [applyDerivDirEps0, A_next]
      have hFourF : ∀ (R_t : Type _) [CommRing R_t] (c m a b : R_t),
          c * (m * a * b) = m * (c * (a * b)) := fun _ _ _ _ _ _ => by ring
      rw [hPz_lead]
      exact hFourF (MvPolynomial (Fin r) F) _ _ _ _
    · push Not at hu_ne
      rcases multilinear_borderDiag_deriv_step S_cur hAdiv_ne hBdiv_ne hbA_div hbB_div with
        hEarly | ⟨v, S_next, sA', EA', A_next, hCardStep, hAnext_ne, hsA', hEA', hbA', hIdentA'⟩
      · left; exact hEarly
      · right
        have hMonNe : (∏ w ∈ S_next, (MvPolynomial.X w : MvPolynomial (Fin r) F)) ≠ 0 := by
          have hEqMon : ∀ T : Finset (Fin r),
              (∏ w ∈ T, (MvPolynomial.X w : MvPolynomial (Fin r) F)) =
                MvPolynomial.monomial (∑ w ∈ T, Finsupp.single w 1) 1 := by
            intro T; induction T using Finset.induction_on with
            | empty => simp
            | @insert w T hw ih =>
              rw [Finset.prod_insert hw, Finset.sum_insert hw, ih, MvPolynomial.X,
                MvPolynomial.monomial_mul_monomial, one_mul]
          rw [hEqMon S_next]; intro h0
          have hc := congrArg (fun q : MvPolynomial (Fin r) F =>
            q.coeff (∑ w ∈ S_next, Finsupp.single w 1)) h0
          simp at hc
        have hTopNe : MvPolynomial.pderiv v (epsCoeff (mvZOrder P_div) P_div) *
            epsCoeff (mvZOrder Q_div) Q_div -
            epsCoeff (mvZOrder P_div) P_div *
            MvPolynomial.pderiv v (epsCoeff (mvZOrder Q_div) Q_div) ≠ 0 := by
          rw [hPdiv_lead, hQdiv_lead, hIdentA']
          exact mul_ne_zero hMonNe hAnext_ne
        rcases (mvZOrder_mul_and_quotient_deriv (F := F) (r := r)).2.2
            v hPdiv_ne hQdiv_ne hu_ne hTopNe with ⟨hPy_ne, _, hPy_lead⟩
        rw [hPdiv_lead, hQdiv_lead, hIdentA'] at hPy_lead
        have hbA_next : HasBorderDiag F r (LHSBound (j + 1)) (4 * 7 ^ (j + 1) * B) A_next :=
          hPadBD (le_trans hsA' hSzY) (le_trans hEA' hEY) hbA'
        exact ⟨DerivDir.y v, S_next, A_next, B_div * B_div, by omega, hAnext_ne,
          mul_ne_zero hBdiv_ne hBdiv_ne, hbA_next, hbB_next, hPy_ne, hQ2_ne, hPy_lead, hQ2_top⟩
  rcases hDirChoice with ⟨c_win, _hc_win, hWinEq⟩ |
    ⟨dir, S_next, A_next, B_next, hCardNext, hAnext_ne, hBnext_ne, hbA_next, hbB_next,
      hP'L_ne, hQ'L_ne, hP'L_lead, hQ'L_lead⟩
  · left
    have hS_card : d + 1 - k ≤ S_cur.card := by omega
    let P_lim := MvPolynomial.C c_win * B_div
    let Q_lim := A_div
    have hbP_lim := hbSc c_win hbB_div
    exact ⟨S_cur, _, _, _, _, P_lim, Q_lim, hS_card, hAdiv_ne, hbP_lim, hbA_div,
      hFinSz, hFinSz, hWinEq⟩
  · right
    let m' := m₂ + 1
    let Gs_tl : Fin m' → GenGate F r := fun u => Gs (σ u.succ)
    let Gs_next : Fin m' → GenGate F r := fun u => nextGenGate dir (Gs_tl u) G_piv
    have hGs_next_spec := fun u : Fin m' =>
      nextGenGate_step_valid hj_lt_m hN_def hB_def dir (hGs_val (σ u.succ)) (hGs_val piv) hPivNumNe
    have hGs_next_val : ∀ u : Fin m', (Gs_next u).StepValid N B s (j + 1) :=
      fun u => (hGs_next_spec u).1
    let C_vec : Fin m' → YZPoly F r := fun u => Classical.choose (hGs_next_spec u).2
    have hCvec_spec : ∀ u : Fin m',
        C_vec u ≠ 0 ∧
        (Gs_next u).evalNum =
          C_vec u * (applyDerivDir dir ((Gs_tl u).evalNum * G_piv.evalDen) *
            ((Gs_tl u).evalDen * G_piv.evalNum) -
            ((Gs_tl u).evalNum * G_piv.evalDen) *
            applyDerivDir dir ((Gs_tl u).evalDen * G_piv.evalNum)) ∧
        (Gs_next u).evalDen = C_vec u * ((Gs_tl u).evalDen * G_piv.evalNum) ^ 2 :=
      fun u => Classical.choose_spec (hGs_next_spec u).2
    have hSwapProd : (∏ i : Fin (m₂ + 2), (Gs i).evalDen) =
        G_piv.evalDen * ∏ u : Fin m', (Gs_tl u).evalDen := by
      rw [← Equiv.prod_comp σ, Fin.prod_univ_succ, Equiv.swap_apply_left]
    have hSwapCross : crossSum (fun i => (Gs i).evalNum) (fun i => (Gs i).evalDen) =
        G_piv.evalNum * (∏ u : Fin m', (Gs_tl u).evalDen) +
          G_piv.evalDen *
            crossSum (fun u => (Gs_tl u).evalNum) (fun u => (Gs_tl u).evalDen) := by
      have hEqCross : crossSum (fun i => (Gs i).evalNum) (fun i => (Gs i).evalDen) =
          crossSum (fun i => (Gs (σ i)).evalNum) (fun i => (Gs (σ i)).evalDen) := by
        unfold crossSum
        rw [← Equiv.sum_comp σ]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        refine congrArg₂ (· * ·) rfl ?_
        have her : (Finset.univ : Finset (Fin (m₂ + 2))).erase (σ i) =
            ((Finset.univ : Finset (Fin (m₂ + 2))).erase i).map σ.toEmbedding := by
          ext x; simp
        rw [her, Finset.prod_map]; rfl
      rw [hEqCross, (crossSum_and_leibniz_rules (R := YZPoly F r)).1]
      dsimp only [σ, G_piv, Gs_tl]
      rw [Equiv.swap_apply_left]
    rw [hSwapProd, hSwapCross] at hEqCur
    rcases yzEpsOrder_spec hPivNumNe with ⟨_, hNpiv_eq, _⟩
    rcases yzEpsOrder_spec hPivDenNe with ⟨_, hDpiv_eq, _⟩
    let a_Np := yzEpsOrder G_piv.evalNum
    let a_Dp := yzEpsOrder G_piv.evalDen
    let N_til := yzStripEps a_Np G_piv.evalNum
    let D_til := yzStripEps a_Dp G_piv.evalDen
    let M_next := M_cur + a_Dp - a_Np
    have hM_sum : M_cur + a_Dp = a_Np + M_next := by dsimp [M_next, a_Np, a_Dp, G_piv]; omega
    let U_div : Fin m' → YZPoly F r := fun u => (Gs_tl u).evalNum * G_piv.evalDen
    let W_div : Fin m' → YZPoly F r := fun u => (Gs_tl u).evalDen * G_piv.evalNum
    let X_til : YZPoly F r :=
      (MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ M_next)) *
          liftYZ P_LHS * Err_den +
        MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ (M_next + 1))) * Err_num) *
        D_til
    let Y_til : YZPoly F r := liftYZ Q_LHS * Err_den * N_til
    have hYtil_ev : evalEps0 Y_til ≠ 0 := by
      dsimp [Y_til]
      rw [map_mul, map_mul, (evalEps0_liftYZ_commutes (F := F) (r := r)).1]
      exact mul_ne_zero (mul_ne_zero hQL_ne hErrDen) hn_piv_ne
    have hXY_eq : X_til * (∏ u : Fin m', W_div u) =
        Y_til * ((∏ u : Fin m', W_div u) + crossSum U_div W_div) := by
      have hCancelFactor :
          G_piv.evalDen * MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ a_Np)) ≠
            0 := by
        refine mul_ne_zero hPivDenNe ?_
        rw [ne_eq, MvPolynomial.C_eq_zero, Polynomial.C_eq_zero]
        exact pow_ne_zero a_Np Polynomial.X_ne_zero
      apply mul_left_cancel₀ hCancelFactor
      have hW_prod :
          (∏ u : Fin m', W_div u) = (∏ u : Fin m', (Gs_tl u).evalDen) * G_piv.evalNum ^ m' := by
        dsimp [W_div]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hU_cross : crossSum U_div W_div =
          G_piv.evalDen * G_piv.evalNum ^ (m' - 1) *
            crossSum (fun u => (Gs_tl u).evalNum) (fun u => (Gs_tl u).evalDen) := by
        unfold crossSum; dsimp [U_div, W_div]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        have hcard_er : ((Finset.univ : Finset (Fin m')).erase u).card = m' - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        have hFourComm : ∀ (R_t : Type _) [CommRing R_t] (a b c d : R_t),
            a * b * (c * d) = b * d * (a * c) := fun _ _ _ _ _ _ => by ring
        rw [hcard_er]
        exact hFourComm (YZPoly F r) _ _ _ _
      have hm'_pow : G_piv.evalNum * G_piv.evalNum ^ (m' - 1) = G_piv.evalNum ^ m' := by
        dsimp [m']; exact (pow_succ' G_piv.evalNum m₂).symm
      have he_sum :
          (MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ a_Np)) : YZPoly F r) *
            (MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ M_next)) : YZPoly F r) =
          (MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ M_cur)) : YZPoly F r) *
            (MvPolynomial.C
              (Polynomial.C ((Polynomial.X : Polynomial F) ^ a_Dp)) : YZPoly F r) := by
        rw [← MvPolynomial.C_mul, ← Polynomial.C_mul, ← pow_add, ← hM_sum,
          pow_add, Polynomial.C_mul, MvPolynomial.C_mul]
      have hXY_ring : ∀ (R_t : Type _) [CommRing R_t]
          (dp np eaNp eaDp eMc eMn e1 pL qL ed en dtil ntil Ptl Stl npm npm1 : R_t),
          eaNp * eMn = eMc * eaDp →
          eaDp * dtil = dp →
          eaNp * ntil = np →
          np * npm1 = npm →
          (eMc * pL * ed + (eMc * e1) * en) * (dp * Ptl) =
            qL * ed * (np * Ptl + dp * Stl) →
          dp * eaNp * (((eMn * pL * ed + (eMn * e1) * en) * dtil) * (Ptl * npm)) =
            dp * eaNp * ((qL * ed * ntil) * (Ptl * npm + dp * npm1 * Stl)) := by
        intro R_t _ dp np eaNp eaDp eMc eMn e1 pL qL ed en dtil ntil Ptl Stl npm npm1
          hES hDt hNt hPm hEq
        calc
          dp * eaNp * (((eMn * pL * ed + (eMn * e1) * en) * dtil) * (Ptl * npm))
            = (((eaNp * eMn) * pL * ed + (eaNp * eMn) * e1 * en) * dtil) * dp * (Ptl * npm) := by
                ring
          _ = ((eMc * pL * ed + (eMc * e1) * en) * (eaDp * dtil)) * dp * (Ptl * npm) := by
                rw [hES]; ring
          _ = ((eMc * pL * ed + (eMc * e1) * en) * (dp * Ptl)) * (dp * npm) := by
                rw [hDt]; ring
          _ = (qL * ed * (np * Ptl + dp * Stl)) * (dp * npm) := by rw [hEq]
          _ = dp * qL * ed * (np * Ptl * npm + dp * (np * npm1) * Stl) := by
                rw [hPm]; ring
          _ = dp * (eaNp * ntil) * qL * ed * (Ptl * npm + dp * npm1 * Stl) := by
                rw [hNt]; ring
          _ = dp * eaNp * ((qL * ed * ntil) * (Ptl * npm + dp * npm1 * Stl)) := by ring
      rw [hW_prod, hU_cross]
      dsimp only [X_til, Y_til]
      have hEqCur' := hEqCur
      rw [pow_succ _ M_cur, Polynomial.C_mul, MvPolynomial.C_mul] at hEqCur'
      rw [pow_succ _ M_next, Polynomial.C_mul, MvPolynomial.C_mul]
      exact hXY_ring (YZPoly F r) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        he_sum hDpiv_eq.symm hNpiv_eq.symm hm'_pow hEqCur'
    rcases applyDerivDir_rules (F := F) (r := r) dir with ⟨hdC, hdAdd, _hdSub, hdMul, _, hliDir, _⟩
    have hLeib := (crossSum_and_leibniz_rules (R := YZPoly F r)).2.2 (applyDerivDir dir)
      (by simpa using hdC 1) hdAdd hdMul X_til Y_til U_div W_div hXY_eq
    rcases (crossSum_and_leibniz_rules (R := YZPoly F r)).2.1 C_vec
      (fun u => applyDerivDir dir (U_div u) * W_div u - U_div u * applyDerivDir dir (W_div u))
      (fun u => W_div u ^ 2) with ⟨hC_prod, hC_cross⟩
    have hNextDenEq : (∏ u : Fin m', (Gs_next u).evalDen) =
        (∏ u : Fin m', C_vec u) * ∏ u : Fin m', W_div u ^ 2 := by
      rw [← hC_prod]; exact Finset.prod_congr rfl fun u _ => (hCvec_spec u).2.2
    have hNextCrossEq :
        crossSum (fun u => (Gs_next u).evalNum) (fun u => (Gs_next u).evalDen) =
        (∏ u : Fin m', C_vec u) *
          crossSum (fun u =>
              applyDerivDir dir (U_div u) * W_div u - U_div u * applyDerivDir dir (W_div u))
            (fun u => W_div u ^ 2) := by
      rw [← hC_cross]
      unfold crossSum
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only
      rw [(hCvec_spec u).2.1]
      exact congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun w _ => (hCvec_spec w).2.2)
    have hScaledLeib : (applyDerivDir dir X_til * Y_til - X_til * applyDerivDir dir Y_til) *
        (∏ u : Fin m', (Gs_next u).evalDen) =
        Y_til ^ 2 * crossSum (fun u => (Gs_next u).evalNum) (fun u => (Gs_next u).evalDen) := by
      have hScaleR : ∀ (R_t : Type _) [CommRing R_t] (a c w y s : R_t),
          a * w = y * s → a * (c * w) = y * (c * s) := by
        intro R_t _ a c w y s h
        calc
          a * (c * w) = c * (a * w) := by ring
          _ = c * (y * s) := by rw [h]
          _ = y * (c * s) := by ring
      rw [hNextDenEq, hNextCrossEq]
      exact hScaleR (YZPoly F r) _ _ _ _ _ hLeib
    let eps1 : YZPoly F r := MvPolynomial.C (Polynomial.C (Polynomial.X : Polynomial F))
    have hSplitEps0 : ∀ Z : YZPoly F r,
        ∃ Δ : YZPoly F r, Z = liftYZ (evalEps0 Z) + eps1 * Δ := by
      have hAddSub : ∀ (R_t : Type _) [CommRing R_t] (z z0 r_rhs : R_t),
          z - z0 = r_rhs → z = z0 + r_rhs := by
        intro R_t _ z z0 r_rhs h
        calc
          z = z0 + (z - z0) := by ring
          _ = z0 + r_rhs := by rw [h]
      intro Z
      have hEv0 : evalEps0 (Z - liftYZ (evalEps0 Z)) = 0 := by
        rw [map_sub, (evalEps0_liftYZ_commutes (F := F) (r := r)).1, sub_self]
      by_cases hZ0 : Z - liftYZ (evalEps0 Z) = 0
      · exact ⟨0, by rw [mul_zero, add_zero]; exact sub_eq_zero.mp hZ0⟩
      · rcases yzEpsOrder_spec hZ0 with ⟨_, hZ_sp, hZ_ev⟩
        have ha_pos : 1 ≤ yzEpsOrder (Z - liftYZ (evalEps0 Z)) := by
          by_contra h0
          have ha0 : yzEpsOrder (Z - liftYZ (evalEps0 Z)) = 0 := by omega
          rw [ha0] at hZ_sp hZ_ev
          simp only [pow_zero, map_one, one_mul] at hZ_sp
          rw [← hZ_sp, hEv0] at hZ_ev
          exact hZ_ev rfl
        let k_rem := yzEpsOrder (Z - liftYZ (evalEps0 Z)) - 1
        have ha_split : yzEpsOrder (Z - liftYZ (evalEps0 Z)) = 1 + k_rem := by
          dsimp [k_rem]; omega
        have heps_pow :
            (MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ (1 + k_rem))) :
              YZPoly F r) =
              eps1 * (MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ k_rem)) :
                YZPoly F r) := by
          dsimp [eps1]
          rw [pow_add, pow_one, Polynomial.C_mul, MvPolynomial.C_mul]
        rw [ha_split, heps_pow, mul_assoc] at hZ_sp
        exact ⟨_, hAddSub (YZPoly F r) _ _ _ hZ_sp⟩
    rcases hSplitEps0 D_til with ⟨Δ_D, hDtil_sp⟩
    rcases hSplitEps0 N_til with ⟨Δ_N, hNtil_sp⟩
    let P'_LHS := applyDerivDirEps0 dir P_div * Q_div - P_div * applyDerivDirEps0 dir Q_div
    let Q'_LHS := Q_div ^ 2
    let Err'_den := Y_til ^ 2
    have hErr'Den_ev : evalEps0 Err'_den ≠ 0 := by
      dsimp [Err'_den]; rw [map_pow]; exact pow_ne_zero 2 hYtil_ev
    let Diff_XY : YZPoly F r :=
      Err_den * (liftYZ P_LHS * liftYZ Q_LHS) * (liftYZ n_piv * Δ_D - liftYZ d_piv * Δ_N) +
        Err_num * D_til * (liftYZ Q_LHS * liftYZ n_piv)
    have hCrossDiff : X_til * liftYZ Q_div =
        MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ M_next)) *
          liftYZ P_div * Y_til +
        MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ (M_next + 1))) *
          Diff_XY := by
      have hId : ∀ (R_t : Type _) [CommRing R_t] (eM e1 pL qL np dp dD dN ed en dtil ntil : R_t),
          dtil = dp + e1 * dD →
          ntil = np + e1 * dN →
          ((eM * pL * ed + (eM * e1) * en) * dtil) * (qL * np) =
            eM * (pL * dp) * (qL * ed * ntil) +
              (eM * e1) * (ed * (pL * qL) * (np * dD - dp * dN) +
                en * dtil * (qL * np)) := by
        intro R_t _ eM e1 pL qL np dp dD dN ed en dtil ntil h1 h2
        rw [h1, h2]; ring
      dsimp [X_til, Y_til, P_div, Q_div, Diff_XY, eps1]
      rw [map_mul liftYZ Q_LHS n_piv, map_mul liftYZ P_LHS d_piv,
        pow_succ, Polynomial.C_mul, MvPolynomial.C_mul]
      exact hId (YZPoly F r) _ _ _ _ _ _ _ _ _ _ _ _ hDtil_sp hNtil_sp
    have hQuotShift : ∃ Err_next : YZPoly F r,
        (applyDerivDir dir X_til * Y_til - X_til * applyDerivDir dir Y_til) * (liftYZ Q_div) ^ 2 =
          MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ M_next)) *
            liftYZ P'_LHS * Err'_den +
          MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ (M_next + 1))) *
            Err_next := by
      let eM : YZPoly F r := MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ M_next))
      let e1 : YZPoly F r := MvPolynomial.C (Polynomial.C (Polynomial.X : Polynomial F))
      let P_z : YZPoly F r := liftYZ P_div
      let Q_z : YZPoly F r := liftYZ Q_div
      have hXQ : X_til * Q_z = eM * P_z * Y_til + eM * e1 * Diff_XY := by
        dsimp [eM, e1, P_z, Q_z]
        have h1 := hCrossDiff
        rw [pow_succ, Polynomial.C_mul, MvPolynomial.C_mul] at h1
        exact h1
      have hd_XQ := congrArg (applyDerivDir dir) hXQ
      have hd_eM : applyDerivDir dir eM = 0 := hdC _
      have hd_e1 : applyDerivDir dir e1 = 0 := hdC _
      rw [hdMul X_til Q_z, hdAdd, hdMul (eM * P_z) Y_til, hdMul eM P_z, hd_eM, zero_mul, zero_add,
        hdMul (eM * e1) Diff_XY, hdMul eM e1, hd_eM, hd_e1, mul_zero, zero_mul, add_zero, zero_mul,
        zero_add] at hd_XQ
      have hP'_lift :
          liftYZ P'_LHS = applyDerivDir dir P_z * Q_z - P_z * applyDerivDir dir Q_z := by
        dsimp only [P'_LHS, P_z, Q_z]
        rw [map_sub, map_mul liftYZ (applyDerivDirEps0 dir P_div) Q_div,
          map_mul liftYZ P_div (applyDerivDirEps0 dir Q_div), hliDir P_div, hliDir Q_div]
      have hQuotId : ∀ (R_t : Type _) [CommRing R_t] (dx x dy y q dq em e1 p dp df ddf : R_t),
          dx * q + x * dq = em * dp * y + em * p * dy + em * e1 * ddf →
          x * q = em * p * y + em * e1 * df →
          (dx * y - x * dy) * q ^ 2 =
            em * (dp * q - p * dq) * y ^ 2 +
              (em * e1) * (ddf * y * q - df * (dq * y + q * dy)) := by
        intro R_t _ dx x dy y q dq em e1 p dp df ddf h1 h2
        calc
          (dx * y - x * dy) * q ^ 2
            = (dx * q + x * dq) * (y * q) - (x * q) * (dq * y + q * dy) := by ring
          _ = (em * dp * y + em * p * dy + em * e1 * ddf) * (y * q) -
                (em * p * y + em * e1 * df) * (dq * y + q * dy) := by rw [h1, h2]
          _ = _ := by ring
      refine ⟨applyDerivDir dir Diff_XY * Y_til * Q_z -
          Diff_XY * (applyDerivDir dir Q_z * Y_til + Q_z * applyDerivDir dir Y_til), ?_⟩
      dsimp [Err'_den]
      rw [hP'_lift, pow_succ (Polynomial.X : Polynomial F) M_next, Polynomial.C_mul,
        MvPolynomial.C_mul]
      exact hQuotId (YZPoly F r) _ _ _ _ _ _ _ _ _ _ _ _ hd_XQ hXQ
    rcases hQuotShift with ⟨Err_next, hQuotEq⟩
    have hEqNext :
        (MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ M_next)) *
            liftYZ P'_LHS * Err'_den +
          MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ (M_next + 1))) *
            Err_next) *
          (∏ u : Fin m', (Gs_next u).evalDen) =
        liftYZ Q'_LHS * Err'_den *
          crossSum (fun u => (Gs_next u).evalNum) (fun u => (Gs_next u).evalDen) := by
      have hNextR : ∀ (R_t : Type _) [CommRing R_t] (a q2 d y2 s : R_t),
          a * d = y2 * s → (a * q2) * d = q2 * y2 * s := by
        intro R_t _ a q2 d y2 s h
        calc
          (a * q2) * d = q2 * (a * d) := by ring
          _ = q2 * (y2 * s) := by rw [h]
          _ = q2 * y2 * s := by ring
      rw [← hQuotEq]
      dsimp only [Q'_LHS, Err'_den]
      rw [map_pow]
      exact hNextR (YZPoly F r) _ _ _ _ _ hScaledLeib
    exact ⟨S_next, A_next, B_next, P'_LHS, Q'_LHS, M_next, Err_next, Err'_den, Gs_next,
      hCardNext, hAnext_ne, hBnext_ne, hbA_next, hbB_next, hP'L_ne, hQ'L_ne,
      hP'L_lead, hQ'L_lead, hErr'Den_ev, hGs_next_val, hEqNext⟩

/-- Strong-induction divide-and-derive elimination loop: eliminates `m_rem` generalized `GenGate`s
in at most `m_rem` divide-and-derive steps, terminating with a pure multilinear monomial
`∏ w ∈ S_final, X w` of cardinality at least `d + 1 - k` represented as a ratio `P_lim / Q_lim`
of bounded `HasBorderDiag` polynomials. -/
theorem didil_inductive_loop {F : Type*} [Field F] [CharZero F]
    {r N B k d s m_init : ℕ} {LHSBound : ℕ → ℕ}
    (hm_le_k : m_init ≤ k)
    (hN_def : N = 8 * 7 ^ m_init * s + m_init + 2)
    (hB_def : B = 512 * (s + d + 4) * 49 ^ m_init)
    (hEj_all : ∀ {j : ℕ}, j ≤ m_init → 2 * 7 ^ j * N ≤ B)
    (hExtSz_all : ∀ {j : ℕ}, j ≤ m_init →
      ((6 + 4 * N) * 7 ^ m_init + 1) * B ^ (20 * (7 ^ j - 1)) ≤ LHSBound j)
    (hFinSz_all : ∀ {j : ℕ}, j ≤ m_init → j < k →
      LHSBound j * LHSBound j * (4 * 7 ^ j * B + B + 1) * (4 * 7 ^ j * B + B + 1) ≤ LHSBound k)
    (hDirSz_all : ∀ {j : ℕ}, j ≤ m_init →
      let s_div := LHSBound j * LHSBound j * (4 * 7 ^ j * B + B + 1)
      let E_div := 4 * 7 ^ j * B + B
      (s_div * s_div * (E_div + E_div + 1) ≤ LHSBound (j + 1)) ∧
      (E_div + E_div ≤ 4 * 7 ^ (j + 1) * B) ∧
      (2 * (s_div * (E_div + 2)) * s_div * (E_div + E_div + 2) ≤ LHSBound (j + 1)) ∧
      (E_div + E_div + 1 ≤ 4 * 7 ^ (j + 1) * B)) :
    ∀ (m_rem : ℕ) (j : ℕ), j + m_rem ≤ m_init →
      ∀ (S_cur : Finset (Fin r)), d ≤ S_cur.card + j →
      ∀ (A_cur B_cur : MvPolynomial (Fin r) F),
        A_cur ≠ 0 → B_cur ≠ 0 →
        HasBorderDiag F r (LHSBound j) (4 * 7 ^ j * B) A_cur →
        HasBorderDiag F r (LHSBound j) (4 * 7 ^ j * B) B_cur →
      ∀ (P_LHS Q_LHS : MvPolynomial (Fin r) (Polynomial F)),
        P_LHS ≠ 0 → Q_LHS ≠ 0 →
        epsCoeff (mvZOrder P_LHS) P_LHS = (∏ w ∈ S_cur, MvPolynomial.X w) * A_cur →
        epsCoeff (mvZOrder Q_LHS) Q_LHS = B_cur →
      ∀ (M_cur : ℕ) (Err_num Err_den : YZPoly F r),
        evalEps0 Err_den ≠ 0 →
      ∀ (Gs : Fin m_rem → GenGate F r),
        (∀ i : Fin m_rem, (Gs i).StepValid N B s j) →
        ((MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ M_cur)) *
            liftYZ P_LHS * Err_den +
          MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ (M_cur + 1))) * Err_num) *
          (∏ i : Fin m_rem, (Gs i).evalDen) =
          liftYZ Q_LHS * Err_den * crossSum (fun i => (Gs i).evalNum) (fun i => (Gs i).evalDen)) →
      ∃ (S_final : Finset (Fin r)) (sP sQ EP EQ : ℕ) (P_lim Q_lim : MvPolynomial (Fin r) F),
        d + 1 - k ≤ S_final.card ∧
        Q_lim ≠ 0 ∧
        HasBorderDiag F r sP EP P_lim ∧
        HasBorderDiag F r sQ EQ Q_lim ∧
        sP * (EP + 1) ≤ LHSBound k ∧
        sQ * (EQ + 1) ≤ LHSBound k ∧
        (∏ w ∈ S_final, MvPolynomial.X w) * Q_lim = P_lim := by
  classical
  have hPadBD : ∀ {s₁ s₂ E₁ E₂ : ℕ} {f : MvPolynomial (Fin r) F},
      s₁ ≤ s₂ → E₁ ≤ E₂ → HasBorderDiag F r s₁ E₁ f → HasBorderDiag F r s₂ E₂ f := by
    intro s₁ s₂ E₁ E₂ f hs hE ⟨M, D, hDM, hAp⟩
    rcases D.padTo_spec (m₂ := s₂) hs (le_trans hDM hE) with ⟨hPE, hPM⟩
    exact ⟨M, D.padTo s₂, hPM, hPE.symm ▸ hAp⟩
  intro m_rem
  induction m_rem using Nat.strong_induction_on with
  | ind m_rem ih =>
    intro j hjm S_cur hCard A_cur B_cur hA_ne hB_ne hbA hbB P_LHS Q_LHS hPL_ne hQL_ne
      hPL_lead hQL_lead M_cur Err_num Err_den hErrDen Gs hGs_val hEqCur
    have hLfac_spec :
        let L_fac :=
          MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ M_cur)) *
            liftYZ P_LHS * Err_den +
          MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ (M_cur + 1))) * Err_num
        L_fac ≠ 0 ∧
        yzEpsOrder L_fac = M_cur ∧
        evalEps0 (yzStripEps M_cur L_fac) = P_LHS * evalEps0 Err_den := by
      let L_til := liftYZ P_LHS * Err_den +
        MvPolynomial.C (Polynomial.C (Polynomial.X : Polynomial F)) * Err_num
      have hFactor :
          MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ M_cur)) *
            liftYZ P_LHS * Err_den +
          MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ (M_cur + 1))) * Err_num =
          MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ M_cur)) * L_til := by
        dsimp only [L_til]
        rw [pow_succ, Polynomial.C_mul, MvPolynomial.C_mul, mul_add,
          ← mul_assoc, ← mul_assoc]
      have hEvTil : evalEps0 L_til = P_LHS * evalEps0 Err_den := by
        dsimp [L_til]
        have hX0 :
            evalEps0 (MvPolynomial.C (Polynomial.C (Polynomial.X : Polynomial F)) : YZPoly F r) =
              0 := by
          simp [evalEps0]
        rw [map_add, map_mul, (evalEps0_liftYZ_commutes (F := F) (r := r)).1,
          map_mul, hX0, zero_mul, add_zero]
      have hEvTil_ne : evalEps0 L_til ≠ 0 := by rw [hEvTil]; exact mul_ne_zero hPL_ne hErrDen
      rcases (yzEpsOrder_mul_and_unique (F := F) (r := r)).1 hFactor hEvTil_ne with
        ⟨hNe, hOrd, hSt⟩
      exact ⟨hNe, hOrd, by rw [hSt, hEvTil]⟩
    rcases m_rem with _ | m₁
    · exfalso
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, crossSum,
        Finset.sum_empty, mul_zero] at hEqCur
      exact hLfac_spec.1 hEqCur
    by_cases hHasZero : ∃ i₀ : Fin (m₁ + 1), (Gs i₀).evalNum = 0
    · rcases hHasZero with ⟨i₀, hi₀_0⟩
      let σ := Equiv.swap (0 : Fin (m₁ + 1)) i₀
      let Gs' : Fin m₁ → GenGate F r := fun u => Gs (σ u.succ)
      have hSwapProd : (∏ i : Fin (m₁ + 1), (Gs i).evalDen) =
          (Gs i₀).evalDen * ∏ u : Fin m₁, (Gs' u).evalDen := by
        rw [← Equiv.prod_comp σ, Fin.prod_univ_succ, Equiv.swap_apply_left]
      have hSwapCross : crossSum (fun i => (Gs i).evalNum) (fun i => (Gs i).evalDen) =
          (Gs i₀).evalDen * crossSum (fun u => (Gs' u).evalNum) (fun u => (Gs' u).evalDen) := by
        have hEqCross : crossSum (fun i => (Gs i).evalNum) (fun i => (Gs i).evalDen) =
            crossSum (fun i => (Gs (σ i)).evalNum) (fun i => (Gs (σ i)).evalDen) := by
          unfold crossSum
          rw [← Equiv.sum_comp σ]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only
          refine congrArg₂ (· * ·) rfl ?_
          have her : (Finset.univ : Finset (Fin (m₁ + 1))).erase (σ i) =
              ((Finset.univ : Finset (Fin (m₁ + 1))).erase i).map σ.toEmbedding := by
            ext x; simp
          rw [her, Finset.prod_map]; rfl
        rw [hEqCross, (crossSum_and_leibniz_rules (R := YZPoly F r)).1]
        dsimp only [σ, Gs']
        rw [Equiv.swap_apply_left, hi₀_0, zero_mul, zero_add]
      rw [hSwapProd, hSwapCross] at hEqCur
      have hDen_i0 : (Gs i₀).evalDen ≠ 0 := (hGs_val i₀).2.2.2.2.2.2.2.2.2.2
      have hEqDrop :
          (MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ M_cur)) *
              liftYZ P_LHS * Err_den +
            MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ (M_cur + 1))) *
              Err_num) *
            (∏ u : Fin m₁, (Gs' u).evalDen) =
          liftYZ Q_LHS * Err_den *
            crossSum (fun u => (Gs' u).evalNum) (fun u => (Gs' u).evalDen) := by
        apply mul_left_cancel₀ hDen_i0
        rw [mul_left_comm, hEqCur, mul_left_comm]
      exact ih m₁ (Nat.lt_succ_self m₁) j (by omega) S_cur hCard A_cur B_cur hA_ne hB_ne hbA hbB
        P_LHS Q_LHS hPL_ne hQL_ne hPL_lead hQL_lead M_cur Err_num Err_den hErrDen Gs'
        (fun u => hGs_val (σ u.succ)) hEqDrop
    push Not at hHasZero
    have hj_le_m : j ≤ m_init := by omega
    have hj_lt_k : j < k := by omega
    rcases m₁ with _ | m₂
    · have hS_card : d + 1 - k ≤ S_cur.card := by omega
      rcases genGate_extract_lead_hasBorderDiag hj_le_m hN_def (hGs_val 0) (hHasZero 0) with
        ⟨hn0_ne, hd0_ne, hbn_raw, hbd_raw⟩
      have hbn : HasBorderDiag F r (LHSBound j) B
          (epsCoeff (mvZOrder (evalEps0 (yzStripEps (yzEpsOrder (Gs 0).evalNum) (Gs 0).evalNum)))
            (evalEps0 (yzStripEps (yzEpsOrder (Gs 0).evalNum) (Gs 0).evalNum))) :=
        hPadBD (hExtSz_all hj_le_m) (hEj_all hj_le_m) hbn_raw
      have hbd : HasBorderDiag F r (LHSBound j) B
          (epsCoeff (mvZOrder (evalEps0 (yzStripEps (yzEpsOrder (Gs 0).evalDen) (Gs 0).evalDen)))
            (evalEps0 (yzStripEps (yzEpsOrder (Gs 0).evalDen) (Gs 0).evalDen))) :=
        hPadBD (hExtSz_all hj_le_m) (hEj_all hj_le_m) hbd_raw
      have hSingle :
          (MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ M_cur)) *
              liftYZ P_LHS * Err_den +
            MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ (M_cur + 1))) *
              Err_num) * (Gs 0).evalDen =
          liftYZ Q_LHS * Err_den * (Gs 0).evalNum := by
        simpa [crossSum, Fin.prod_univ_one, Fin.sum_univ_one] using hEqCur
      have hQL_Err_ne : liftYZ Q_LHS * Err_den ≠ 0 ∧ yzEpsOrder (liftYZ Q_LHS * Err_den) = 0 ∧
          evalEps0 (yzStripEps 0 (liftYZ Q_LHS * Err_den)) = Q_LHS * evalEps0 Err_den := by
        have hEv : evalEps0 (liftYZ Q_LHS * Err_den) = Q_LHS * evalEps0 Err_den := by
          rw [map_mul, (evalEps0_liftYZ_commutes (F := F) (r := r)).1]
        have hEvNe : evalEps0 (liftYZ Q_LHS * Err_den) ≠ 0 := by
          rw [hEv]; exact mul_ne_zero hQL_ne hErrDen
        have hPow0 : liftYZ Q_LHS * Err_den =
            MvPolynomial.C (Polynomial.C ((Polynomial.X : Polynomial F) ^ 0)) *
              (liftYZ Q_LHS * Err_den) := by
          simp only [pow_zero, map_one, one_mul]
        rcases (yzEpsOrder_mul_and_unique (F := F) (r := r)).1 hPow0 hEvNe with
          ⟨h1, h2, h3⟩
        exact ⟨h1, h2, by rw [h3, hEv]⟩
      have hDen0_ne := (hGs_val 0).2.2.2.2.2.2.2.2.2.2
      rcases (yzEpsOrder_mul_and_unique (F := F) (r := r)).2 hLfac_spec.1 hDen0_ne with
        ⟨_, _, hEvLHS⟩
      rcases (yzEpsOrder_mul_and_unique (F := F) (r := r)).2 hQL_Err_ne.1 (hHasZero 0) with
        ⟨_, _, hEvRHS⟩
      rw [hSingle, hEvRHS, hLfac_spec.2.1, hLfac_spec.2.2,
        hQL_Err_ne.2.1, hQL_Err_ne.2.2] at hEvLHS
      let n₀ := evalEps0 (yzStripEps (yzEpsOrder (Gs 0).evalNum) (Gs 0).evalNum)
      let d₀ := evalEps0 (yzStripEps (yzEpsOrder (Gs 0).evalDen) (Gs 0).evalDen)
      have hLimEq : P_LHS * d₀ = Q_LHS * n₀ := by
        apply mul_right_cancel₀ hErrDen
        rw [mul_right_comm P_LHS d₀, ← hEvLHS, mul_right_comm Q_LHS n₀]
      rcases (mvZOrder_mul_and_quotient_deriv (F := F) (r := r)).1 hPL_ne hd0_ne with
        ⟨_, _, hLeadL⟩
      rcases (mvZOrder_mul_and_quotient_deriv (F := F) (r := r)).1 hQL_ne hn0_ne with
        ⟨_, _, hLeadR⟩
      have hTopEq : epsCoeff (mvZOrder P_LHS) P_LHS * epsCoeff (mvZOrder d₀) d₀ =
          epsCoeff (mvZOrder Q_LHS) Q_LHS * epsCoeff (mvZOrder n₀) n₀ := by
        rw [← hLeadL, ← hLeadR, hLimEq]
      rw [hPL_lead, hQL_lead] at hTopEq
      let d_lead := epsCoeff (mvZOrder d₀) d₀
      let n_lead := epsCoeff (mvZOrder n₀) n₀
      let P_lim := B_cur * n_lead
      let Q_lim := A_cur * d_lead
      have hQlim_ne : Q_lim ≠ 0 := mul_ne_zero hA_ne (mvZOrder_spec hd0_ne).2.1
      rcases hasBorderDiag_closure_rules (F := F) (n := r) with ⟨_, _, _, _, hbMul, _⟩
      have hbP_lim := hbMul hbB hbn
      have hbQ_lim := hbMul hbA hbd
      have hFinSz := hFinSz_all hj_le_m hj_lt_k
      exact ⟨S_cur, _, _, _, _, P_lim, Q_lim, hS_card, hQlim_ne, hbP_lim, hbQ_lim,
        hFinSz, hFinSz, by dsimp [P_lim, Q_lim]; rw [← mul_assoc]; exact hTopEq⟩
    · rcases didil_step_pivot_and_deriv (F := F) (r := r) (N := N) (B := B)
          (k := k) (d := d) (s := s) (m_init := m_init) (m₂ := m₂) (j := j) (LHSBound := LHSBound)
          hjm hm_le_k hN_def hB_def
          (hEj_all hj_le_m) (hExtSz_all hj_le_m) (hFinSz_all hj_le_m hj_lt_k) (hDirSz_all hj_le_m)
          S_cur hCard hA_ne hB_ne hbA hbB hPL_ne hQL_ne hPL_lead hQL_lead
          M_cur Err_num Err_den hErrDen Gs hGs_val hHasZero hLfac_spec hEqCur with
        hWin | ⟨S_next, A_next, B_next, P'_LHS, Q'_LHS, M_next, Err_next, Err'_den, Gs_next,
          hCardNext, hAnext_ne, hBnext_ne, hbA_next, hbB_next, hP'L_ne, hQ'L_ne,
          hP'L_lead, hQ'L_lead, hErr'Den_ev, hGs_next_val, hEqNext⟩
      · exact hWin
      · exact ih (m₂ + 1) (Nat.lt_succ_self (m₂ + 1)) (j + 1) (by omega) S_next hCardNext
          A_next B_next hAnext_ne hBnext_ne hbA_next hbB_next P'_LHS Q'_LHS hP'L_ne hQ'L_ne
          hP'L_lead hQ'L_lead M_next Err_next Err'_den hErr'Den_ev Gs_next hGs_next_val hEqNext

/-- **Divide-and-Derive Inductive Linearization Reduction**:
Over any characteristic-zero field `F`, whenever `1 ≤ k`, `k < d`, and `sumProdPoly F (k + 1) d`
belongs to `HasBorderSigmaPiSigma F ((k + 1) * d) k s`, there exist `r : ℕ`, a variable subset
`S_final : Finset (Fin r)` of cardinality `d + 1 - k ≤ S_final.card`, and polynomials
`P_lim, Q_lim : MvPolynomial (Fin r) F` with `Q_lim ≠ 0`, `HasBorderDiag F r sP EP P_lim`,
`HasBorderDiag F r sQ EQ Q_lim`, size-degree products
`sP * (EP + 1), sQ * (EQ + 1) ≤ (512 * (s + d + 4)) ^ (72 * k * 7 ^ k)`, and
`(∏ w ∈ S_final, X w) * Q_lim = P_lim`. -/
theorem didil_border_reduction {F : Type*} [Field F] [CharZero F]
    {k d s : ℕ} (hk : 1 ≤ k) (hkd : k < d)
    (hBorder : HasBorderSigmaPiSigma F ((k + 1) * d) k s (sumProdPoly F (k + 1) d)) :
    ∃ (r : ℕ) (S_final : Finset (Fin r)) (sP sQ EP EQ : ℕ)
      (P_lim Q_lim : MvPolynomial (Fin r) F),
      d + 1 - k ≤ S_final.card ∧
      Q_lim ≠ 0 ∧
      HasBorderDiag F r sP EP P_lim ∧
      HasBorderDiag F r sQ EQ Q_lim ∧
      sP * (EP + 1) ≤ (512 * (s + d + 4)) ^ (72 * k * 7 ^ k) ∧
      sQ * (EQ + 1) ≤ (512 * (s + d + 4)) ^ (72 * k * 7 ^ k) ∧
      (∏ w ∈ S_final, MvPolynomial.X w) * Q_lim = P_lim := by
  classical
  obtain ⟨m_init, t, hm_le_k, ht_le_km, ht_le_n, L_mat, basisIdx, hInj, hBas,
    M₀, vEps, G_init, rem₀, hFanSum, hAllNH, hEqInit⟩ :=
      allNonHomog_border_reduction hBorder
  let r := (k + 1) * d - t
  have ht_le_k : t ≤ k := by omega
  obtain ⟨B_set, R_high, hB_card, hPhiSplit, _hCompNe0⟩ :=
    phiSplit_sumProdPoly_isolates_pure_monomial hkd ht_le_k ht_le_n L_mat basisIdx hInj hBas
  let polyMvToMv : Polynomial (MvPolynomial (Fin r) F) →+* MvPolynomial (Fin r) (Polynomial F) :=
    Polynomial.eval₂RingHom (MvPolynomial.map Polynomial.C) (MvPolynomial.C Polynomial.X)
  let phiSplitEps : MvPolynomial (Fin r) (Polynomial F) →ₐ[Polynomial F] YZPoly F r :=
    MvPolynomial.aeval fun w : Fin r =>
      (if w ∈ B_set then MvPolynomial.C (Polynomial.X : Polynomial (Polynomial F))
       else MvPolynomial.C (Polynomial.X ^ 2 : Polynomial (Polynomial F))) * MvPolynomial.X w
  have hPhiComm : ∀ g : MvPolynomial (Fin r) F,
      phiSplitEps (liftEps g) = liftYZ (polyMvToMv (phiSplitMap B_set g)) := by
    intro g
    unfold liftEps phiSplitEps phiSplitMap
    induction g using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      change MvPolynomial.C (Polynomial.C (Polynomial.C c)) =
        liftYZ (polyMvToMv (Polynomial.C (MvPolynomial.C c)))
      simp only [polyMvToMv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        MvPolynomial.map_C, liftYZ, Polynomial.coe_mapRingHom, Polynomial.map_C]
    | add p q ihp ihq =>
      rw [map_add, map_add, ihp, ihq, map_add, map_add, map_add]
    | mul_X p w ihp =>
      rw [map_mul, MvPolynomial.map_X, map_mul, map_mul, map_mul, map_mul,
        ihp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      refine congrArg₂ (· * ·) rfl ?_
      split_ifs with hw
      · dsimp only [polyMvToMv, liftYZ]
        rw [map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
          MvPolynomial.map_X, map_mul, MvPolynomial.map_X, MvPolynomial.map_C,
          Polynomial.coe_mapRingHom, Polynomial.map_X, mul_comm]
      · dsimp only [polyMvToMv, liftYZ]
        rw [map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
          MvPolynomial.map_X, map_mul, MvPolynomial.map_X, map_pow, map_pow, MvPolynomial.map_C,
          Polynomial.coe_mapRingHom, Polynomial.map_X, mul_comm]
  let P_LHS_0 : MvPolynomial (Fin r) (Polynomial F) :=
    polyMvToMv (phiSplitMap B_set (compHomogLinear L_mat (sumProdPoly F (k + 1) d)))
  have hPLHS0_eq : P_LHS_0 =
      (MvPolynomial.C Polynomial.X) ^ d *
        MvPolynomial.map Polynomial.C (∏ w ∈ B_set, MvPolynomial.X w) +
        (MvPolynomial.C Polynomial.X) ^ (d + 1) * polyMvToMv R_high := by
    dsimp [P_LHS_0]
    rw [hPhiSplit]
    simp only [polyMvToMv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    ring
  have hMonB_ne : (∏ w ∈ B_set, (MvPolynomial.X w : MvPolynomial (Fin r) F)) ≠ 0 := by
    have hEqMon : ∀ T : Finset (Fin r),
        (∏ w ∈ T, (MvPolynomial.X w : MvPolynomial (Fin r) F)) =
          MvPolynomial.monomial (∑ w ∈ T, Finsupp.single w 1) 1 := by
      intro T; induction T using Finset.induction_on with
      | empty => simp
      | @insert w T hw ih =>
        rw [Finset.prod_insert hw, Finset.sum_insert hw, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hEqMon B_set]
    intro h0
    exact one_ne_zero (MvPolynomial.monomial_eq_zero.mp h0)
  have hPLHS0_zord : P_LHS_0 ≠ 0 ∧ mvZOrder P_LHS_0 = d ∧
      epsCoeff (mvZOrder P_LHS_0) P_LHS_0 = (∏ w ∈ B_set, MvPolynomial.X w) * 1 := by
    have hVan : ∀ u < d, epsCoeff u P_LHS_0 = 0 := by
      intro u hu; ext α
      rw [hPLHS0_eq, coeff_epsCoeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Polynomial.coeff_add, ← map_pow, ← map_pow, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul',
        ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
      simp
    have hAt : epsCoeff d P_LHS_0 = ∏ w ∈ B_set, MvPolynomial.X w := by
      ext α
      rw [hPLHS0_eq, coeff_epsCoeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Polynomial.coeff_add, ← map_pow, ← map_pow, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul',
        ite_eq_left le_rfl, Nat.sub_self, ite_eq_right (by omega), add_zero,
        MvPolynomial.coeff_map, Polynomial.coeff_C_zero]
    have hNe : P_LHS_0 ≠ 0 := by
      intro h0; rw [h0] at hAt; apply hMonB_ne; rw [← hAt]; simp
    rcases mvZOrder_spec hNe with ⟨hOV, hON, _⟩
    have hOrd : mvZOrder P_LHS_0 = d := le_antisymm
      (by by_contra hg; exact hMonB_ne (hAt ▸ hOV d (Nat.lt_of_not_le hg)))
      (by by_contra hl; exact hON (hVan _ (Nat.lt_of_not_le hl)))
    exact ⟨hNe, hOrd, by rw [hOrd, hAt, mul_one]⟩
  let N := 8 * 7 ^ m_init * s + m_init + 2
  let B := 512 * (s + d + 4) * 49 ^ m_init
  let N_z := (6 + 4 * N) * 7 ^ m_init
  let yzGateOf : Fin m_init → YZGate F r := fun i =>
    { fanin := (G_init i).fanin
      factors := fun j =>
        { constCoeff := Polynomial.C ((G_init i).factors j).constCoeff
          linCoeff := fun w =>
            (if w ∈ B_set then Polynomial.X else Polynomial.X ^ 2) *
              Polynomial.C (((G_init i).factors j).linCoeff w) } }
  let Gs₀ : Fin m_init → GenGate F r := fun i =>
    { uList := [yzGateOf i]
      vList := []
      ast := .epsScale (Polynomial.X ^ vEps i * (G_init i).scale) }
  have hGs₀_valid : ∀ i : Fin m_init, (Gs₀ i).StepValid N B s 0 := by
    intro i
    have hNH := (hAllNH i).2
    have hFan_le : (G_init i).fanin ≤ s :=
      le_trans (Finset.single_le_sum (f := fun j : Fin m_init => (G_init j).fanin)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hFanSum
    have hyz_val : (yzGateOf i).ValidYZGate := by
      intro j
      dsimp [yzGateOf]
      refine ⟨Polynomial.natDegree_C _, ?_, fun w => ⟨?_, ?_⟩⟩
      · simp only [← Polynomial.constantCoeff_apply]
        have hcj := hNH.2 j
        simpa [PiSigmaGate.mapRing, AffineForm.mapRing] using hcj
      · split_ifs <;> simp
      · split_ifs
        · refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_X, Polynomial.natDegree_C]; omega
        · refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C]
    refine ⟨fun U hU => by simp only [Gs₀, List.mem_singleton] at hU; subst hU; exact hyz_val,
      fun V hV => by simp [Gs₀] at hV,
      trivial,
      by simp [Gs₀, yzGateOf, hFan_le],
      by simp [Gs₀],
      by simp [Gs₀, DLogRatAST.derivDepth],
      by simp [Gs₀, DLogRatAST.zDegBound],
      by simp [Gs₀, DLogRatAST.expBound],
      by simp [Gs₀, DLogRatAST.cZBound],
      by simp [Gs₀, DLogRatAST.sizeBound],
      by simp [Gs₀, GenGate.evalDen, evalYZGateList, evalExactAST]⟩
  have hGs₀_eval : ∀ i : Fin m_init,
      (Gs₀ i).evalNum = phiSplitEps ((Polynomial.X ^ vEps i : Polynomial F) • (G_init i).evalPoly) ∧
      (Gs₀ i).evalDen = 1 := by
    have hphi_C : ∀ p : Polynomial F,
        phiSplitEps (MvPolynomial.C p) = MvPolynomial.C (Polynomial.C p) := by
      intro p; dsimp only [phiSplitEps]; rw [MvPolynomial.aeval_C]; rfl
    have hphi_X : ∀ w : Fin r,
        phiSplitEps (MvPolynomial.X w) =
          (if w ∈ B_set then MvPolynomial.C (Polynomial.X : Polynomial (Polynomial F))
           else MvPolynomial.C (Polynomial.X ^ 2 : Polynomial (Polynomial F))) * MvPolynomial.X w :=
      fun w => MvPolynomial.aeval_X _ w
    have hsmul_C_yz : ∀ (p : Polynomial F) (Z : YZPoly F r),
        p • Z = MvPolynomial.C (Polynomial.C p) * Z := by
      intro p Z; rw [Algebra.smul_def]; rfl
    intro i
    refine ⟨?_, by simp [Gs₀, GenGate.evalDen, evalYZGateList, evalExactAST]⟩
    have hfac : ∀ j : Fin (G_init i).fanin,
        ((yzGateOf i).factors j).evalPoly =
          phiSplitEps (((G_init i).factors j).evalPoly) := by
      intro j
      unfold AffineForm.evalPoly
      dsimp only [yzGateOf]
      rw [map_add phiSplitEps, hphi_C, map_sum phiSplitEps]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun w _ => ?_)
      rw [map_mul phiSplitEps, hphi_C, hphi_X, MvPolynomial.C_mul,
        mul_comm (MvPolynomial.C _) (MvPolynomial.C (Polynomial.C _)), mul_assoc]
      split_ifs <;> rfl
    dsimp only [Gs₀, GenGate.evalNum, evalYZGateList, evalExactAST]
    rw [List.map_singleton, List.prod_singleton]
    unfold YZGate.evalProd
    dsimp only [yzGateOf]
    rw [map_smul, hsmul_C_yz, PiSigmaGate.evalPoly, map_mul phiSplitEps, map_prod phiSplitEps,
      Finset.prod_congr rfl fun j _ => hfac j, hphi_C,
      Polynomial.C_mul, MvPolynomial.C_mul,
      mul_comm _ (MvPolynomial.C _ * MvPolynomial.C _), mul_assoc]
  have hInitCleared :
      (MvPolynomial.C (Polynomial.C (Polynomial.X ^ M₀ : Polynomial F)) * liftYZ P_LHS_0 * 1 +
        MvPolynomial.C (Polynomial.C (Polynomial.X ^ (M₀ + 1) : Polynomial F)) * phiSplitEps rem₀) *
        (∏ i : Fin m_init, (Gs₀ i).evalDen) =
      liftYZ 1 * 1 * crossSum (fun i => (Gs₀ i).evalNum) (fun i => (Gs₀ i).evalDen) := by
    have hAp := congrArg phiSplitEps hEqInit
    rw [map_add, map_smul, map_smul, map_sum, hPhiComm] at hAp
    have hsmul_yz : ∀ (e : ℕ) (Z : YZPoly F r),
        (Polynomial.X ^ e : Polynomial F) • Z =
          MvPolynomial.C (Polynomial.C (Polynomial.X ^ e : Polynomial F)) * Z := by
      intro e Z; rw [Algebra.smul_def]; rfl
    rw [hsmul_yz, hsmul_yz] at hAp
    have hden1 : ∀ i : Fin m_init, (Gs₀ i).evalDen = 1 := fun i => (hGs₀_eval i).2
    have hprod1 : (∏ i : Fin m_init, (Gs₀ i).evalDen) = 1 :=
      Finset.prod_eq_one fun i _ => hden1 i
    have hcross : crossSum (fun i => (Gs₀ i).evalNum) (fun i => (Gs₀ i).evalDen) =
        ∑ i : Fin m_init,
          phiSplitEps ((Polynomial.X ^ vEps i : Polynomial F) • (G_init i).evalPoly) := by
      unfold crossSum
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp1 : (∏ j ∈ (Finset.univ : Finset (Fin m_init)).erase i, (Gs₀ j).evalDen) = 1 :=
        Finset.prod_eq_one fun j _ => hden1 j
      dsimp only
      rw [hp1, mul_one, (hGs₀_eval i).1]
    rw [hprod1, mul_one, mul_one, map_one, one_mul, one_mul, hcross]
    exact hAp
  let LHSBound : ℕ → ℕ := fun j => B ^ (24 * 7 ^ j - 20)
  have hB_ge : 2048 ≤ B := by
    dsimp [B]
    have h49_pos : 1 ≤ 49 ^ m_init := Nat.one_le_pow m_init 49 (by omega)
    calc
      2048 = 2048 * 1 := (Nat.mul_one 2048).symm
      _ ≤ (512 * (s + d + 4)) * 49 ^ m_init := Nat.mul_le_mul (by omega) h49_pos
  have hNz_le_B2 : N_z + 1 ≤ B ^ 2 := by
    dsimp [N_z, N, B]
    have h7m_pos : 1 ≤ 7 ^ m_init := Nat.one_le_pow m_init 7 (by omega)
    have h49_pos : 1 ≤ 49 ^ m_init := Nat.one_le_pow m_init 49 (by omega)
    have hm_7 : m_init ≤ 7 ^ m_init := by
      clear *-
      induction m_init with
      | zero => omega
      | succ m ih => rw [pow_succ]; have := Nat.one_le_pow m 7 (by omega); omega
    have hN_7 : 8 * 7 ^ m_init * s + m_init + 2 ≤ (8 * s + 3) * 7 ^ m_init := by
      calc
        8 * 7 ^ m_init * s + m_init + 2
          = (8 * s) * 7 ^ m_init + m_init + 2 * 1 := by ring
        _ ≤ (8 * s) * 7 ^ m_init + 7 ^ m_init + 2 * 7 ^ m_init :=
            Nat.add_le_add (Nat.add_le_add_left hm_7 _) (Nat.mul_le_mul_left 2 h7m_pos)
        _ = (8 * s + 3) * 7 ^ m_init := by ring
    have h7sq : 7 ^ m_init * 7 ^ m_init = 49 ^ m_init := by rw [← Nat.mul_pow]
    calc
      (6 + 4 * (8 * 7 ^ m_init * s + m_init + 2)) * 7 ^ m_init + 1
        ≤ (6 + 4 * ((8 * s + 3) * 7 ^ m_init)) * 7 ^ m_init + 1 :=
          Nat.add_le_add_right
            (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hN_7) 6)) 1
      _ = 6 * 7 ^ m_init + (32 * s + 12) * (7 ^ m_init * 7 ^ m_init) + 1 := by ring
      _ = 6 * 7 ^ m_init + (32 * s + 12) * 49 ^ m_init + 1 := by rw [h7sq]
      _ ≤ 6 * 49 ^ m_init + (32 * s + 12) * 49 ^ m_init + 1 * 49 ^ m_init := by
          refine Nat.add_le_add (Nat.add_le_add_right
            (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) m_init)) _) ?_
          simpa using h49_pos
      _ = (32 * s + 19) * (49 ^ m_init * 1) := by ring
      _ ≤ ((512 * (s + d + 4)) * (512 * (s + d + 4))) * (49 ^ m_init * 49 ^ m_init) := by
          refine Nat.mul_le_mul ?_ (Nat.mul_le_mul_left _ h49_pos)
          calc
            32 * s + 19 ≤ (512 * (s + d + 4)) * 1 := by omega
            _ ≤ (512 * (s + d + 4)) * (512 * (s + d + 4)) := Nat.mul_le_mul_left _ (by omega)
      _ = (512 * (s + d + 4) * 49 ^ m_init) ^ 2 := by ring
  have hEj_all : ∀ {j : ℕ}, j ≤ m_init → 2 * 7 ^ j * N ≤ B := by
    intro j hj_le_m
    dsimp [N, B]
    have h7m_pos : 1 ≤ 7 ^ m_init := Nat.one_le_pow m_init 7 (by omega)
    have h1 : 7 ^ j * 7 ^ m_init ≤ 49 ^ m_init := by
      calc
        7 ^ j * 7 ^ m_init ≤ 7 ^ m_init * 7 ^ m_init :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hj_le_m)
        _ = 49 ^ m_init := by rw [← Nat.mul_pow]
    have hm_7 : m_init ≤ 7 ^ m_init := by
      clear *-
      induction m_init with
      | zero => omega
      | succ m ih => rw [pow_succ]; have := Nat.one_le_pow m 7 (by omega); omega
    have hN_7 : 8 * 7 ^ m_init * s + m_init + 2 ≤ (8 * s + 3) * 7 ^ m_init := by
      calc
        8 * 7 ^ m_init * s + m_init + 2
          = (8 * s) * 7 ^ m_init + m_init + 2 * 1 := by ring
        _ ≤ (8 * s) * 7 ^ m_init + 7 ^ m_init + 2 * 7 ^ m_init :=
            Nat.add_le_add (Nat.add_le_add_left hm_7 _) (Nat.mul_le_mul_left 2 h7m_pos)
        _ = (8 * s + 3) * 7 ^ m_init := by ring
    calc
      2 * 7 ^ j * (8 * 7 ^ m_init * s + m_init + 2)
        ≤ 2 * 7 ^ j * ((8 * s + 3) * 7 ^ m_init) := Nat.mul_le_mul_left _ hN_7
      _ = (16 * s + 6) * (7 ^ j * 7 ^ m_init) := by ring
      _ ≤ (16 * s + 6) * 49 ^ m_init := Nat.mul_le_mul_left _ h1
      _ ≤ (512 * (s + d + 4)) * 49 ^ m_init := Nat.mul_le_mul_right _ (by omega)
  have hExtSz_all : ∀ {j : ℕ}, j ≤ m_init → (N_z + 1) * B ^ (20 * (7 ^ j - 1)) ≤ LHSBound j := by
    intro j _
    dsimp [LHSBound]
    calc
      (N_z + 1) * B ^ (20 * (7 ^ j - 1))
        ≤ B ^ 2 * B ^ (20 * (7 ^ j - 1)) := Nat.mul_le_mul_right _ hNz_le_B2
      _ = B ^ (2 + 20 * (7 ^ j - 1)) := by rw [← pow_add]
      _ ≤ B ^ (24 * 7 ^ j - 20) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          have h7_pos : 1 ≤ 7 ^ j := Nat.one_le_pow j 7 (by decide)
          omega
  have hPadBD : ∀ {s₁ s₂ E₁ E₂ : ℕ} {f : MvPolynomial (Fin r) F},
      s₁ ≤ s₂ → E₁ ≤ E₂ → HasBorderDiag F r s₁ E₁ f → HasBorderDiag F r s₂ E₂ f := by
    intro s₁ s₂ E₁ E₂ f hs hE ⟨M, D, hDM, hAp⟩
    rcases D.padTo_spec (m₂ := s₂) hs (le_trans hDM hE) with ⟨hPE, hPM⟩
    exact ⟨M, D.padTo s₂, hPM, hPE.symm ▸ hAp⟩
  have h7j_le_B_all : ∀ {j : ℕ}, j ≤ m_init → 7 ^ j ≤ B := by
    intro j hj_le
    dsimp [B]
    have h1 : 7 ^ j ≤ 49 ^ m_init :=
      le_trans (Nat.pow_le_pow_right (by decide) hj_le)
        (Nat.pow_le_pow_left (by decide) m_init)
    calc
      7 ^ j = 1 * 7 ^ j := (Nat.one_mul _).symm
      _ ≤ (512 * (s + d + 4)) * 49 ^ m_init := Nat.mul_le_mul (by omega) h1
  have hB2_to_B3 : ∀ {c : ℕ}, c ≤ 2048 → c * B ^ 2 ≤ B ^ 3 := by
    intro c hc
    have hcB : c ≤ B := le_trans hc hB_ge
    calc
      c * B ^ 2 ≤ B * B ^ 2 := Nat.mul_le_mul_right _ hcB
      _ = B ^ 3 := by ring
  have hExp_bound_all : ∀ {j : ℕ}, j ≤ m_init → 4 * 7 ^ j * B + B + 1 ≤ B ^ 3 := by
    intro j hj_le
    have h7B := h7j_le_B_all hj_le
    have h1B : 1 ≤ B := by omega
    calc
      4 * 7 ^ j * B + B + 1
        ≤ 4 * B * B + 1 * B * B + 1 * B * B :=
          Nat.add_le_add
            (Nat.add_le_add
              (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 4 h7B))
              (by simpa using Nat.mul_le_mul_right B h1B))
            (by simpa using Nat.mul_le_mul h1B h1B)
      _ = 6 * B ^ 2 := by ring
      _ ≤ B ^ 3 := hB2_to_B3 (by decide)
  have hFinSz_all : ∀ {j : ℕ}, j ≤ m_init → j < k →
      LHSBound j * LHSBound j * (4 * 7 ^ j * B + B + 1) * (4 * 7 ^ j * B + B + 1) ≤
        LHSBound k := by
    intro j hj_le hj_lt_k
    have hExp := hExp_bound_all hj_le
    dsimp [LHSBound]
    calc
      B ^ (24 * 7 ^ j - 20) * B ^ (24 * 7 ^ j - 20) *
          (4 * 7 ^ j * B + B + 1) * (4 * 7 ^ j * B + B + 1)
        ≤ B ^ (24 * 7 ^ j - 20) * B ^ (24 * 7 ^ j - 20) * B ^ 3 * B ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hExp) hExp
      _ = B ^ ((24 * 7 ^ j - 20) + (24 * 7 ^ j - 20) + 6) := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ B ^ (24 * 7 ^ k - 20) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          have h7_pos : 1 ≤ 7 ^ j := Nat.one_le_pow j 7 (by decide)
          have h7_step : 7 * 7 ^ j ≤ 7 ^ k := by
            rw [← pow_succ']
            exact Nat.pow_le_pow_right (by decide) hj_lt_k
          omega
  have hDirSz_all : ∀ {j : ℕ}, j ≤ m_init →
      let s_div := LHSBound j * LHSBound j * (4 * 7 ^ j * B + B + 1)
      let E_div := 4 * 7 ^ j * B + B
      (s_div * s_div * (E_div + E_div + 1) ≤ LHSBound (j + 1)) ∧
      (E_div + E_div ≤ 4 * 7 ^ (j + 1) * B) ∧
      (2 * (s_div * (E_div + 2)) * s_div * (E_div + E_div + 2) ≤ LHSBound (j + 1)) ∧
      (E_div + E_div + 1 ≤ 4 * 7 ^ (j + 1) * B) := by
    intro j hj_le
    dsimp only
    have h7B := h7j_le_B_all hj_le
    have h1B : 1 ≤ B := by omega
    have h7_pos : 1 ≤ 7 ^ j := Nat.one_le_pow j 7 (by decide)
    have hs_div_le :
        LHSBound j * LHSBound j * (4 * 7 ^ j * B + B + 1) ≤ B ^ 3 * (LHSBound j) ^ 2 := by
      calc
        LHSBound j * LHSBound j * (4 * 7 ^ j * B + B + 1)
          ≤ (LHSBound j) ^ 2 * B ^ 3 := by
            rw [sq]; exact Nat.mul_le_mul_left _ (hExp_bound_all hj_le)
        _ = B ^ 3 * (LHSBound j) ^ 2 := by ring
    have hStepLHS : B ^ 12 * (LHSBound j) ^ 4 ≤ LHSBound (j + 1) := by
      dsimp [LHSBound]
      rw [← pow_mul, ← pow_add]
      refine Nat.pow_le_pow_right (by omega) ?_
      rw [pow_succ' 7 j]
      omega
    have hE2_B3 : (4 * 7 ^ j * B + B) + (4 * 7 ^ j * B + B) + 1 ≤ B ^ 3 := by
      calc
        (4 * 7 ^ j * B + B) + (4 * 7 ^ j * B + B) + 1
          = 8 * 7 ^ j * B + 2 * B + 1 := by ring
        _ ≤ 8 * B * B + 2 * B * B + 1 * B * B :=
            Nat.add_le_add
              (Nat.add_le_add
                (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 8 h7B))
                (by
                  calc
                    2 * B = 2 * B * 1 := (Nat.mul_one _).symm
                    _ ≤ 2 * B * B := Nat.mul_le_mul_left (2 * B) h1B))
              (by simpa using Nat.mul_le_mul h1B h1B)
        _ = 11 * B ^ 2 := by ring
        _ ≤ B ^ 3 := hB2_to_B3 (by decide)
    have hE_p2_B3 : (4 * 7 ^ j * B + B) + 2 ≤ B ^ 3 := by
      calc
        (4 * 7 ^ j * B + B) + 2
          ≤ 4 * B * B + 1 * B * B + 2 * B * B :=
            Nat.add_le_add
              (Nat.add_le_add
                (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 4 h7B))
                (by simpa using Nat.mul_le_mul_right B h1B))
              (by
                calc
                  2 = 2 * 1 * 1 := by ring
                  _ ≤ 2 * B * B := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1B) h1B)
        _ = 7 * B ^ 2 := by ring
        _ ≤ B ^ 3 := hB2_to_B3 (by decide)
    have h2E_p2_B3 : 2 * ((4 * 7 ^ j * B + B) + (4 * 7 ^ j * B + B) + 2) ≤ B ^ 3 := by
      calc
        2 * ((4 * 7 ^ j * B + B) + (4 * 7 ^ j * B + B) + 2)
          = 16 * 7 ^ j * B + 4 * B + 4 := by ring
        _ ≤ 16 * B * B + 4 * B * B + 4 * B * B :=
            Nat.add_le_add
              (Nat.add_le_add
                (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 16 h7B))
                (by
                  calc
                    4 * B = 4 * B * 1 := (Nat.mul_one _).symm
                    _ ≤ 4 * B * B := Nat.mul_le_mul_left (4 * B) h1B))
              (by
                calc
                  4 = 4 * 1 * 1 := by ring
                  _ ≤ 4 * B * B := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1B) h1B)
        _ = 24 * B ^ 2 := by ring
        _ ≤ B ^ 3 := hB2_to_B3 (by decide)
    have hE_next1 : (4 * 7 ^ j * B + B) + (4 * 7 ^ j * B + B) + 1 ≤ 4 * 7 ^ (j + 1) * B := by
      rw [pow_succ' 7 j]
      calc
        (4 * 7 ^ j * B + B) + (4 * 7 ^ j * B + B) + 1
          ≤ (8 * 7 ^ j + 2) * B + 1 * B := by
            have heq : (4 * 7 ^ j * B + B) + (4 * 7 ^ j * B + B) = (8 * 7 ^ j + 2) * B := by ring
            rw [heq]; exact Nat.add_le_add_left (by simpa using h1B) _
        _ = (8 * 7 ^ j + 3) * B := by ring
        _ ≤ (4 * (7 * 7 ^ j)) * B := Nat.mul_le_mul_right B (by omega)
        _ = 4 * (7 * 7 ^ j) * B := by ring
    refine ⟨?_, le_trans (Nat.le_succ _) hE_next1, ?_, hE_next1⟩
    · refine le_trans ?_ hStepLHS
      calc
        (LHSBound j * LHSBound j * (4 * 7 ^ j * B + B + 1)) *
            (LHSBound j * LHSBound j * (4 * 7 ^ j * B + B + 1)) *
            ((4 * 7 ^ j * B + B) + (4 * 7 ^ j * B + B) + 1)
          ≤ (B ^ 3 * (LHSBound j) ^ 2) * (B ^ 3 * (LHSBound j) ^ 2) * B ^ 3 :=
            Nat.mul_le_mul (Nat.mul_le_mul hs_div_le hs_div_le) hE2_B3
        _ = B ^ 9 * (LHSBound j) ^ 4 := by ring
        _ ≤ B ^ 12 * (LHSBound j) ^ 4 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide))
    · refine le_trans ?_ hStepLHS
      calc
        2 * ((LHSBound j * LHSBound j * (4 * 7 ^ j * B + B + 1)) * ((4 * 7 ^ j * B + B) + 2)) *
            (LHSBound j * LHSBound j * (4 * 7 ^ j * B + B + 1)) *
            ((4 * 7 ^ j * B + B) + (4 * 7 ^ j * B + B) + 2)
          = ((LHSBound j * LHSBound j * (4 * 7 ^ j * B + B + 1)) * ((4 * 7 ^ j * B + B) + 2)) *
              (LHSBound j * LHSBound j * (4 * 7 ^ j * B + B + 1)) *
              (2 * ((4 * 7 ^ j * B + B) + (4 * 7 ^ j * B + B) + 2)) := by ring
        _ ≤ ((B ^ 3 * (LHSBound j) ^ 2) * B ^ 3) * (B ^ 3 * (LHSBound j) ^ 2) * B ^ 3 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hs_div_le hE_p2_B3) hs_div_le) h2E_p2_B3
        _ = B ^ 12 * (LHSBound j) ^ 4 := by ring
  rcases hasBorderDiag_closure_rules (F := F) (n := r) with ⟨hbConst, _, _, _, _, _⟩
  have hb1 : HasBorderDiag F r (LHSBound 0) (4 * 7 ^ 0 * B) 1 := by
    have h1_c : (1 : MvPolynomial (Fin r) F) = MvPolynomial.C 1 := rfl
    rw [h1_c]
    refine hPadBD ?_ (Nat.zero_le _) (hbConst 1)
    dsimp [LHSBound]; exact Nat.one_le_pow _ B (by omega)
  have hQ0_zord : (1 : MvPolynomial (Fin r) (Polynomial F)) ≠ 0 ∧
      epsCoeff (mvZOrder (1 : MvPolynomial (Fin r) (Polynomial F)))
        (1 : MvPolynomial (Fin r) (Polynomial F)) = (1 : MvPolynomial (Fin r) F) := by
    have h1_ne : (1 : MvPolynomial (Fin r) (Polynomial F)) ≠ 0 := one_ne_zero
    have h0_eq : epsCoeff 0 (1 : MvPolynomial (Fin r) (Polynomial F)) = 1 := by
      ext1 α; simp [coeff_epsCoeff, MvPolynomial.coeff_one]; split_ifs <;> simp
    have hord0 : mvZOrder (1 : MvPolynomial (Fin r) (Polynomial F)) = 0 := by
      by_contra hpos
      have hv := (mvZOrder_spec h1_ne).1 0 (Nat.pos_of_ne_zero hpos)
      rw [h0_eq] at hv; exact one_ne_zero hv
    exact ⟨h1_ne, by rw [hord0, h0_eq]⟩
  obtain ⟨S_final, sP, sQ, EP, EQ, P_lim, Q_lim, hCardF, hQlim_ne, hbP, hbQ, hsEP, hsEQ,
      hFinalEq⟩ :=
    didil_inductive_loop (F := F) (r := r) (N := N) (B := B)
      (k := k) (d := d) (s := s) (m_init := m_init) (LHSBound := LHSBound)
      hm_le_k rfl rfl hEj_all hExtSz_all hFinSz_all hDirSz_all
      m_init 0 (by omega) B_set (by omega) 1 1 one_ne_zero one_ne_zero hb1 hb1
      P_LHS_0 1 hPLHS0_zord.1 hQ0_zord.1 hPLHS0_zord.2.2 hQ0_zord.2 M₀ (phiSplitEps rem₀) 1
      (by simp [evalEps0]) Gs₀ hGs₀_valid hInitCleared
  have hLHS_final : LHSBound k ≤ (512 * (s + d + 4)) ^ (72 * k * 7 ^ k) := by
    let Base := 512 * (s + d + 4)
    have hBase_ge : 49 ≤ Base := by dsimp [Base]; omega
    have hB_le : B ≤ Base ^ (2 * k + 1) := by
      dsimp [B, Base]
      calc
        Base * 49 ^ m_init ≤ Base * 49 ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hm_le_k)
        _ ≤ Base * Base ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBase_ge k)
        _ = Base ^ (k + 1) := by rw [pow_succ']
        _ ≤ Base ^ (2 * k + 1) := Nat.pow_le_pow_right (by dsimp [Base]; omega) (by omega)
    dsimp [LHSBound]
    calc
      B ^ (24 * 7 ^ k - 20) ≤ (Base ^ (2 * k + 1)) ^ (24 * 7 ^ k - 20) :=
        Nat.pow_le_pow_left hB_le _
      _ = Base ^ ((2 * k + 1) * (24 * 7 ^ k - 20)) := by rw [← pow_mul]
      _ ≤ Base ^ (72 * k * 7 ^ k) := by
          refine Nat.pow_le_pow_right (by dsimp [Base]; omega) ?_
          have h2k1 : 2 * k + 1 ≤ 3 * k := by omega
          calc
            (2 * k + 1) * (24 * 7 ^ k - 20) ≤ (3 * k) * (24 * 7 ^ k) :=
              Nat.mul_le_mul h2k1 (Nat.sub_le _ _)
            _ = 72 * k * 7 ^ k := by ring
  exact ⟨r, S_final, sP, sQ, EP, EQ, P_lim, Q_lim, hCardF, hQlim_ne, hbP, hbQ,
    le_trans hsEP hLHS_final, le_trans hsEQ hLHS_final, hFinalEq⟩

end Cslib.Circuits.Arithmetic.BorderDepthThree
